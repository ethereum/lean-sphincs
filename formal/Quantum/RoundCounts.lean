module

public import Quantum.KeygenRounds

@[expose] public section

/-!
# The number of rounds of key generation

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), part 9. `Quantum/KeygenRounds.lean` bounds
the bad fraction of key generation by `n'² / 2^511` with `n' = chainSteps + keygenRounds`,
`keygenRounds` the maximum number of sponge rounds of key generation over the tables. This file
bounds that number by an expression in the parameters, `keygenRoundBound`.

* **The rounds of the primitives.** `roundsListWith φ impl computation`, the rounds of a
  computation whose queries the implementation `impl` answers (`roundsList φ` is the instance
  at the sponges over `φ`); `RoundsLE φ impl computation n`: the computation makes at most `n`
  rounds under `φ` and `impl`; closed under `pure`, `bind`, `map`, `ite`, `dite`, `sequenceFin`,
  `sequenceDep` (`roundsLE_*`), with a Keccak-256 call of `b` bytes making `b / 136 + 1`
  rounds (`roundsLE_oracleHash`, `roundsLE_tweakableHash`) and a derivation at most
  `derivationBlocks` (`roundsLE_deriveSecrets`).
* **The rounds of key generation.** One lemma per seeded algorithm of key generation, in the
  order of `Quantum/HonestValues.lean`: a chain step is one round, a leaf hash `leafRounds`
  rounds, a one-time key `leafCost = derivationBlocks + v (w - 1) + leafRounds` rounds with its
  leaf, a kept tree of height `z` at most `2^z (leafCost + 1) - 1` rounds (`roundsLE_treeNodes`),
  the spine one round per level; **`roundsLE_keygenFromSeed`**: at most `keygenRoundBound`
  rounds, under any permutation and at any seed.
* **The bound.** `keygenRounds_le`: `keygenRounds ≤ keygenRoundBound`;
  `fraction_badTable_keygen'`: the bad fraction of key generation is at most `n'² / 2^511` with
  `n' = chainSteps + keygenRoundBound`, under `n' ≤ 2^1599`.
* **The numbers.** `domainCount_le_reachable`: the hidden derivations are at most
  `numLayers · 2^subtreeHeight + 2^subtreeHeight · forsTrees + 2` (the reachable ones inject
  into a layer with a tree of the kept subtree and a kept leaf, or a landed index with a FORS
  tree, `hiddenIndex`), at most `2^40` by the parameter limits; `chainSteps ≤ 2^51`,
  `keygenRoundBound ≤ 2^43`, so `n' ≤ 2^52` (`chainSteps_add_keygenRoundBound_le`) and
  **`fraction_badTable_keygen_le`**: the bad fraction of key generation is at most
  `2^104 / 2^511`, with no hypothesis, and `fraction_not_goodSeedStage_numeric`: the seed
  stage's own bad fraction is at most `2^102 / 2^511`.

**Status.** This file states no security bound: it counts rounds. No theorem concludes
`QuantumStronglyUnforgeableRpm` at this stage.
-/

open Finset OracleComp OracleSpec
open scoped ENNReal
open leanSphincs.Keccak (rate padFirst shakePadFirst padBlock)
open leanSphincs.Concrete (rootTree)

namespace leanSphincs.Quantum

variable [Params]

/-! ## The rounds of a computation, by its structure -/

section rounds

variable (φ : Equiv.Perm SpongeState)

theorem length_absorbInputs (state : SpongeState) :
    ∀ blocks : List RateBits, (absorbInputs φ state blocks).length = blocks.length
  | [] => rfl
  | block :: rest => by
    rw [absorbInputs_cons, List.length_cons, List.length_cons, length_absorbInputs _ rest]

theorem length_roundsOf_inl (input : HashInput) :
    (roundsOf φ (.inl input)).length = input.length / 136 + 1 := by
  rw [roundsOf_inl, length_absorbInputs, length_blocks]

theorem length_roundsOf_inr (input : HashInput) (read : ShakeRead) :
    (roundsOf φ (.inr (input, read))).length = input.length / 136 + 1 + (read.blocks - 1) := by
  rw [roundsOf_inr, length_absorbInputs, List.length_append, length_blocks, List.length_replicate]

/-- **The rounds of a computation** under an implementation of its queries and a permutation of
the rounds: the queries are those the implementation makes, the rounds those of the permutation.
`roundsList φ` is the instance at the sponges over `φ`. -/
def roundsListWith (impl : QueryImpl SchemeHashSpec Id) {α : Type}
    (computation : OracleComp SchemeHashSpec α) : List SpongeState :=
  (queries impl computation).flatMap (roundsOf φ)

theorem roundsList_eq_roundsListWith {α : Type} (computation : OracleComp SchemeHashSpec α) :
    roundsList φ computation = roundsListWith φ (viewHashes φ) computation :=
  rfl

variable (impl : QueryImpl SchemeHashSpec Id)

theorem roundsListWith_bind {α β : Type} (computation : OracleComp SchemeHashSpec α)
    (continuation : α → OracleComp SchemeHashSpec β) :
    roundsListWith φ impl (computation >>= continuation) =
      roundsListWith φ impl computation ++
        roundsListWith φ impl (continuation (simulateQ impl computation).run) := by
  rw [roundsListWith, queries_bind, List.flatMap_append]
  rfl

theorem roundsListWith_map {α β : Type} (function : α → β)
    (computation : OracleComp SchemeHashSpec α) :
    roundsListWith φ impl (function <$> computation) = roundsListWith φ impl computation := by
  rw [roundsListWith, queries_map]
  rfl

theorem roundsListWith_ite {α : Type} (condition : Prop) [Decidable condition]
    (computation computation' : OracleComp SchemeHashSpec α) :
    roundsListWith φ impl (if condition then computation else computation') =
      if condition then roundsListWith φ impl computation
      else roundsListWith φ impl computation' := by
  split_ifs <;> rfl

theorem roundsListWith_dite {α : Type} (condition : Prop) [Decidable condition]
    (computation : condition → OracleComp SchemeHashSpec α)
    (computation' : ¬ condition → OracleComp SchemeHashSpec α) :
    roundsListWith φ impl (if h : condition then computation h else computation' h) =
      if h : condition then roundsListWith φ impl (computation h)
      else roundsListWith φ impl (computation' h) := by
  split_ifs <;> rfl

/-- **A computation makes at most `n` rounds** under the permutation, its queries answered by the
implementation. -/
def RoundsLE {α : Type} (computation : OracleComp SchemeHashSpec α) (n : ℕ) : Prop :=
  (roundsListWith φ impl computation).length ≤ n

variable {φ} {impl}

theorem roundsLE_pure {α : Type} (value : α) (n : ℕ) :
    RoundsLE φ impl (pure value : OracleComp SchemeHashSpec α) n :=
  Nat.zero_le _

theorem RoundsLE.mono {α : Type} {computation : OracleComp SchemeHashSpec α} {n m : ℕ}
    (h : RoundsLE φ impl computation n) (hnm : n ≤ m) : RoundsLE φ impl computation m :=
  h.trans hnm

theorem roundsLE_bind {α β : Type} {computation : OracleComp SchemeHashSpec α}
    {continuation : α → OracleComp SchemeHashSpec β} {n m : ℕ} (h : RoundsLE φ impl computation n)
    (h' : ∀ value, RoundsLE φ impl (continuation value) m) :
    RoundsLE φ impl (computation >>= continuation) (n + m) := by
  rw [RoundsLE, roundsListWith_bind, List.length_append]
  exact Nat.add_le_add h (h' _)

/-- A computation followed by a pure continuation makes its rounds. -/
theorem roundsLE_bind_pure {α β : Type} {computation : OracleComp SchemeHashSpec α} {n : ℕ}
    (h : RoundsLE φ impl computation n) (function : α → β) :
    RoundsLE φ impl (computation >>= fun value ↦ pure (function value)) n :=
  (roundsLE_bind h fun _ ↦ roundsLE_pure _ 0).mono (by omega)

theorem roundsLE_map {α β : Type} (function : α → β) {computation : OracleComp SchemeHashSpec α}
    {n : ℕ} (h : RoundsLE φ impl computation n) : RoundsLE φ impl (function <$> computation) n := by
  rw [RoundsLE, roundsListWith_map]
  exact h

theorem roundsLE_ite {α : Type} (condition : Prop) [Decidable condition]
    {computation computation' : OracleComp SchemeHashSpec α} {n : ℕ}
    (h : condition → RoundsLE φ impl computation n)
    (h' : ¬ condition → RoundsLE φ impl computation' n) :
    RoundsLE φ impl (if condition then computation else computation') n := by
  rw [RoundsLE, roundsListWith_ite]
  split_ifs with hcondition
  · exact h hcondition
  · exact h' hcondition

theorem roundsLE_dite {α : Type} (condition : Prop) [Decidable condition]
    {computation : condition → OracleComp SchemeHashSpec α}
    {computation' : ¬ condition → OracleComp SchemeHashSpec α} {n : ℕ}
    (h : ∀ hcondition, RoundsLE φ impl (computation hcondition) n)
    (h' : ∀ hcondition, RoundsLE φ impl (computation' hcondition) n) :
    RoundsLE φ impl (if hcondition : condition then computation hcondition
      else computation' hcondition) n := by
  rw [RoundsLE, roundsListWith_dite]
  split_ifs with hcondition
  · exact h hcondition
  · exact h' hcondition

theorem roundsLE_sequenceFin {α : Type} {m : ℕ} :
    ∀ {n : ℕ} {computation : Fin n → OracleComp SchemeHashSpec α},
      (∀ i, RoundsLE φ impl (computation i) m) →
        RoundsLE φ impl (Concrete.sequenceFin computation) (n * m)
  | 0, _, _ => roundsLE_pure _ _
  | n + 1, computation, h => by
    simp only [Concrete.sequenceFin]
    refine (roundsLE_bind (h 0) fun _ ↦ roundsLE_bind
      (roundsLE_sequenceFin fun i : Fin n ↦ h i.succ) fun _ ↦ roundsLE_pure _ 0).mono ?_
    rw [Nat.succ_mul]
    omega

theorem roundsLE_sequenceDep {m : ℕ} :
    ∀ {n : ℕ} {α : Fin n → Type}
      {computation : (i : Fin n) → OracleComp SchemeHashSpec (Option (α i))},
      (∀ i, RoundsLE φ impl (computation i) m) →
        RoundsLE φ impl (Concrete.sequenceDep computation) (n * m)
  | 0, _, _, _ => roundsLE_pure _ _
  | n + 1, α, computation, h => by
    simp only [Concrete.sequenceDep]
    refine (roundsLE_bind (m := n * m) (h 0) fun head ↦ ?_).mono (by rw [Nat.succ_mul]; omega)
    cases head with
    | none => exact roundsLE_pure _ _
    | some head =>
      refine (roundsLE_bind (m := 0) (roundsLE_sequenceDep fun i ↦ h i.succ) fun tail ↦ ?_).mono
        (by omega)
      cases tail <;> exact roundsLE_pure _ 0

theorem roundsLE_oracleHash (input : HashInput) :
    RoundsLE φ impl (Concrete.oracleHash input : OracleComp SchemeHashSpec HashOutput)
      (input.length / 136 + 1) := by
  rw [RoundsLE, roundsListWith, queries_oracleHash, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, length_roundsOf_inl]

theorem roundsLE_tweakableHash (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    RoundsLE φ impl
      (Concrete.tweakableHash parameter domain payload : OracleComp SchemeHashSpec Digest)
      ((hashBytes + 22 + payload.length) / 136 + 1) := by
  simp only [Concrete.tweakableHash]
  refine (roundsLE_bind (roundsLE_oracleHash _) fun _ ↦ roundsLE_pure _ 0).mono ?_
  rw [length_tweakableHashInput]

theorem roundsLE_deriveSecrets (read : ShakeRead) (parameter : PublicParameter)
    (domain : KeygenDomain) (seed : MasterSeed) :
    RoundsLE φ impl
      (deriveSecrets read parameter domain seed : OracleComp SchemeHashSpec ShakeOutput)
      derivationBlocks := by
  rw [RoundsLE, roundsListWith, queries_deriveSecrets, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, length_roundsOf_inr, length_keygenHashInput]
  have hbytes := hashBytes_eq
  have hblocks := ShakeRead.blocks_le read
  have hpos : 0 < read.blocks := Nat.succ_pos _
  omega

end rounds

/-! ## The rounds of key generation -/

/-- The rounds of a leaf hash: a tweakable hash of `v` digests. -/
def leafRounds : ℕ := (hashBytes + 22 + numChains * hashBytes) / 136 + 1

/-- The rounds of a one-time key with its leaf: the derivation, `v` chains of `w - 1` steps,
the leaf hash. -/
def leafCost : ℕ := derivationBlocks + numChains * (chainLength - 1) + leafRounds

/-- **The rounds of key generation**: the key derivation, the surrogates, the kept tree, the
spine. -/
def keygenRoundBound : ℕ :=
  derivationBlocks + (derivationBlocks + (2 ^ keptHeight topLayer * (leafCost + 1) - 1) +
    (layerHeight topLayer - keptHeight topLayer))

section keygen

variable (φ : Equiv.Perm SpongeState) (impl : QueryImpl SchemeHashSpec Id)
  (parameter : PublicParameter) (seed : MasterSeed)

theorem roundsLE_otsSecrets (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    RoundsLE φ impl (Seeded.otsSecrets parameter lay tree leaf seed : OracleComp SchemeHashSpec _)
      derivationBlocks := by
  simp only [Seeded.otsSecrets]
  exact roundsLE_bind_pure (roundsLE_deriveSecrets _ _ _ _) _

/-- A chain step is one round: its payload is one digest. -/
theorem roundsLE_chainWalk (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chain : ChainIndex) :
    ∀ (start steps : ℕ) (value : Digest),
      RoundsLE φ impl (Concrete.chainWalk parameter lay tree leaf chain start steps value :
        OracleComp SchemeHashSpec Digest) steps
  | _, 0, _ => roundsLE_pure _ _
  | start, steps + 1, value => by
    simp only [Concrete.chainWalk]
    refine roundsLE_bind (roundsLE_chainWalk lay tree leaf chain start steps value)
      fun previous ↦ roundsLE_dite _ (fun _ ↦ ?_) fun _ ↦ roundsLE_pure _ _
    refine (roundsLE_tweakableHash _ _ _).mono ?_
    have hbytes := hashBytes_eq
    rw [length_bytesLE_digest]
    omega

theorem roundsLE_oneTimePublicKey (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    RoundsLE φ impl
      (Seeded.oneTimePublicKey parameter lay tree leaf seed : OracleComp SchemeHashSpec _)
      (derivationBlocks + numChains * (chainLength - 1)) := by
  simp only [Seeded.oneTimePublicKey]
  exact roundsLE_bind (roundsLE_otsSecrets φ impl parameter seed lay tree leaf) fun _ ↦
    roundsLE_sequenceFin fun _ ↦ roundsLE_chainWalk φ impl parameter lay tree leaf _ _ _ _

theorem roundsLE_leafHash (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (endpoints : ChainIndex → Digest) :
    RoundsLE φ impl
      (Concrete.leafHash parameter lay tree leaf endpoints : OracleComp SchemeHashSpec _)
      leafRounds := by
  simp only [Concrete.leafHash]
  refine (roundsLE_tweakableHash _ _ _).mono ?_
  rw [SeededHashes.length_leafPayload]
  exact le_rfl

/-- A node hash is one round: its payload is two digests. -/
theorem roundsLE_nodeHash (lay : Layer) (tree : TreeIndex) (level nodeIdx : ℕ)
    (left right : Digest) :
    RoundsLE φ impl (Concrete.tweakableHash parameter (.node lay tree level nodeIdx)
      (Concrete.nodePayload left right) : OracleComp SchemeHashSpec _) 1 := by
  refine (roundsLE_tweakableHash _ _ _).mono ?_
  have hbytes := hashBytes_eq
  rw [SeededHashes.length_nodePayload]
  omega

theorem two_pow_succ_mul (level c : ℕ) : 2 ^ (level + 1) * c = 2 * (2 ^ level * c) := by
  rw [pow_succ, Nat.mul_comm (2 ^ level) 2, Nat.mul_assoc]

/-- **A kept tree of height `level` makes at most `2^level (leafCost + 1) - 1` rounds.** -/
theorem roundsLE_treeNode (lay : Layer) (tree : TreeIndex) :
    ∀ level nodeIdx : ℕ,
      RoundsLE φ impl (Seeded.treeNode parameter lay tree seed level nodeIdx :
        OracleComp SchemeHashSpec _) (2 ^ level * (leafCost + 1) - 1)
  | 0, nodeIdx => by
    simp only [Seeded.treeNode]
    refine (roundsLE_bind (roundsLE_oneTimePublicKey φ impl parameter seed lay tree _) fun _ ↦
      roundsLE_leafHash φ impl parameter lay tree _ _).mono ?_
    rw [pow_zero, Nat.one_mul, leafCost]
    omega
  | level + 1, nodeIdx => by
    simp only [Seeded.treeNode]
    refine (roundsLE_bind (roundsLE_treeNode lay tree level (2 * nodeIdx)) fun _ ↦
      roundsLE_bind (roundsLE_treeNode lay tree level (2 * nodeIdx + 1)) fun _ ↦
        roundsLE_nodeHash φ impl parameter lay tree _ _ _ _).mono ?_
    rw [two_pow_succ_mul]
    have := Nat.one_le_two_pow (n := level)
    have : 1 ≤ 2 ^ level * (leafCost + 1) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero
      (by omega) (Nat.succ_ne_zero _))
    omega

theorem roundsLE_treeNodes (lay : Layer) (tree : TreeIndex) :
    ∀ level nodeIdx : ℕ,
      RoundsLE φ impl (Seeded.treeNodes parameter lay tree seed level nodeIdx :
        OracleComp SchemeHashSpec _) (2 ^ level * (leafCost + 1) - 1)
  | 0, nodeIdx => by
    simp only [Seeded.treeNodes]
    refine (roundsLE_bind (roundsLE_oneTimePublicKey φ impl parameter seed lay tree _) fun _ ↦
      roundsLE_bind (roundsLE_leafHash φ impl parameter lay tree _ _) fun _ ↦
        roundsLE_pure _ 0).mono ?_
    rw [pow_zero, Nat.one_mul, leafCost]
    omega
  | level + 1, nodeIdx => by
    simp only [Seeded.treeNodes]
    refine (roundsLE_bind (roundsLE_treeNodes lay tree level (2 * nodeIdx)) fun _ ↦
      roundsLE_bind (roundsLE_treeNodes lay tree level (2 * nodeIdx + 1)) fun _ ↦
        roundsLE_bind (roundsLE_nodeHash φ impl parameter lay tree _ _ _ _) fun _ ↦
          roundsLE_pure _ 0).mono ?_
    rw [two_pow_succ_mul]
    have := Nat.one_le_two_pow (n := level)
    have : 1 ≤ 2 ^ level * (leafCost + 1) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero
      (by omega) (Nat.succ_ne_zero _))
    omega

theorem roundsLE_surrogates (lay : Layer) :
    RoundsLE φ impl (Seeded.surrogates parameter seed lay : OracleComp SchemeHashSpec _)
      derivationBlocks := by
  simp only [Seeded.surrogates]
  exact roundsLE_ite _ (fun _ ↦ roundsLE_bind_pure (roundsLE_deriveSecrets _ _ _ _) _)
    fun _ ↦ roundsLE_pure _ _

theorem roundsLE_spineNode (lay : Layer) (tree : TreeIndex) (sibling : ℕ → Digest)
    (keptRoot : Digest) :
    ∀ steps : ℕ,
      RoundsLE φ impl (Seeded.spineNode parameter lay tree sibling keptRoot steps :
        OracleComp SchemeHashSpec _) steps
  | 0 => roundsLE_pure _ _
  | steps + 1 => by
    simp only [Seeded.spineNode]
    exact roundsLE_bind (roundsLE_spineNode lay tree sibling keptRoot steps) fun _ ↦
      roundsLE_nodeHash φ impl parameter lay tree _ _ _ _

theorem roundsLE_keygenRest (prf : HashOutput) :
    RoundsLE φ impl (keygenRest parameter seed prf)
      (derivationBlocks + (2 ^ keptHeight topLayer * (leafCost + 1) - 1) +
        (layerHeight topLayer - keptHeight topLayer)) := by
  simp only [keygenRest]
  exact (roundsLE_bind (roundsLE_surrogates φ impl parameter seed topLayer) fun _ ↦
    roundsLE_bind (roundsLE_treeNodes φ impl parameter seed topLayer rootTree _ _) fun _ ↦
      roundsLE_bind (roundsLE_spineNode φ impl parameter topLayer rootTree _ _ _) fun _ ↦
        roundsLE_pure _ 0).mono (by omega)

/-- **Key generation makes at most `keygenRoundBound` rounds**, under any permutation. -/
theorem roundsLE_keygenFromSeed :
    RoundsLE φ impl (Seeded.keygenFromSeed seed : OracleComp SchemeHashSpec _)
      keygenRoundBound := by
  rw [keygenFromSeed_eq]
  exact (roundsLE_bind (roundsLE_deriveSecrets _ _ _ _) fun keys ↦
    roundsLE_keygenRest φ impl _ seed _).mono (by rw [keygenRoundBound])

end keygen

section sup

variable {ι : Type} [Fintype ι]

theorem sup_univ_le (f : ι → ℕ) {n : ℕ} (h : ∀ i, f i ≤ n) : univ.sup f ≤ n :=
  Finset.sup_le fun i _ ↦ h i

end sup

/-- **The rounds of key generation are at most `keygenRoundBound`.** -/
theorem keygenRounds_le : keygenRounds ≤ keygenRoundBound := by
  rw [keygenRounds]
  exact sup_univ_le (fun θ : SlottedTable ↦
    (roundsList (spongePerm θ.1.1 θ.1.2.1) (keygenOf θ.1.2.2)).length) fun θ ↦
      roundsLE_keygenFromSeed _ _ _

/-- **The bad fraction of key generation**, with the rounds counted: at most `n'² / 2^511`,
`n' = chainSteps + keygenRoundBound ≤ 2^1599`. -/
theorem fraction_badTable_keygen' (hn : chainSteps + keygenRoundBound ≤ 2 ^ 1599) :
    (#(univ.filter (BadTable keygenOf)) : ℝ≥0∞) / Fintype.card SlottedTable ≤
      ((chainSteps + keygenRoundBound) * (chainSteps + keygenRoundBound) : ℕ) / 2 ^ 511 :=
  fraction_badTable_keccak keygenOf ⟨noStagedFirstBlockAt_keygen, fun _ ↦
    roundsLE_keygenFromSeed _ _ _⟩ hn

end leanSphincs.Quantum

namespace leanSphincs.Quantum

variable [Params]

/-! ## The numbers

The size hypothesis `chainSteps + keygenRoundBound ≤ 2^1599` is discharged from the parameter
limits (`Params`): at most `6` layers, an index and a kept subtree of at most `34` bits, a top
layer of at most `32` levels, at most `36` FORS trees of height at most `13`. -/

theorem numLayers_le_six : numLayers ≤ 6 := by
  have h1 := Params.lowerHeight_ge
  have h2 := Params.lower_le
  have h3 := Params.totalHeight_le
  have h4 := Nat.mul_le_mul_right numLayers h1
  omega

theorem two_pow_totalHeight_le : 2 ^ totalHeight ≤ 2 ^ 34 :=
  Nat.pow_le_pow_right (by decide) Params.totalHeight_le

theorem two_pow_maxLayerHeight_le : 2 ^ maxLayerHeight ≤ 2 ^ 32 :=
  Nat.pow_le_pow_right (by decide) maxLayerHeight_le_32

/-- **The number of derivations of the type**: the one-time keys of every layer, tree and
leaf, the FORS trees of every instance, the surrogates, the key derivation. The hidden
derivations are the reachable ones among them (`Quantum/SeedStage.lean`). -/
theorem card_keygenDomain_eq :
    Fintype.card KeygenDomain = numLayers * (2 ^ totalHeight * 2 ^ maxLayerHeight) +
      (2 ^ totalHeight * forsTrees + (1 + 1)) := by
  rw [Fintype.card_congr keygenDomainEquiv]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]

/-- The index types the hidden derivations inject into: a layer with a tree of the kept subtree
and a kept leaf, a landed index with a FORS tree, the surrogates, the key derivation. -/
abbrev HiddenIndex : Type :=
  (Σ lay : Layer, Fin (2 ^ treeBits lay) × Fin (2 ^ keptHeight lay)) ⊕
    ({index : Index // Landed index} × FTree) ⊕ Unit ⊕ Unit

/-- A reachable derivation as its indices. -/
def hiddenIndex : HiddenDomain → HiddenIndex
  | ⟨.ots lay tree leaf, hreach⟩ =>
    .inl ⟨lay, (⟨tree.val, hreach.1⟩,
      ⟨leaf.val, (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).1 hreach.2⟩)⟩
  | ⟨.fors index κ, hreach⟩ => .inr (.inl (⟨index, hreach⟩, κ))
  | ⟨.surrogates, _⟩ => .inr (.inr (.inl ()))
  | ⟨.keys, _⟩ => .inr (.inr (.inr ()))

theorem hiddenIndex_injective : Function.Injective hiddenIndex := by
  intro domain domain' h
  obtain ⟨domain, hreach⟩ := domain
  obtain ⟨domain', hreach'⟩ := domain'
  cases domain with
  | ots lay tree leaf =>
    cases domain' with
    | ots lay' tree' leaf' =>
      simp only [hiddenIndex, Sum.inl.injEq, Sigma.mk.inj_iff] at h
      obtain ⟨rfl, h⟩ := h
      have h' := eq_of_heq h
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h'
      obtain ⟨h1, h2⟩ := h'
      have h1' : tree = tree' := Fin.ext h1
      have h2' : leaf = leaf' := Fin.ext h2
      subst h1' h2'
      rfl
    | fors _ _ => exact absurd h Sum.inl_ne_inr
    | surrogates => exact absurd h Sum.inl_ne_inr
    | keys => exact absurd h Sum.inl_ne_inr
  | fors index κ =>
    cases domain' with
    | ots _ _ _ => exact absurd h Sum.inr_ne_inl
    | fors index' κ' =>
      simp only [hiddenIndex, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      have h1' : index = index' := congrArg Subtype.val h1
      subst h1'
      rfl
    | surrogates => exact absurd (Sum.inr.inj h) Sum.inl_ne_inr
    | keys => exact absurd (Sum.inr.inj h) Sum.inl_ne_inr
  | surrogates =>
    cases domain' with
    | ots _ _ _ => exact absurd h Sum.inr_ne_inl
    | fors _ _ => exact absurd (Sum.inr.inj h) Sum.inr_ne_inl
    | surrogates => rfl
    | keys => exact absurd (Sum.inr.inj (Sum.inr.inj h)) Sum.inl_ne_inr
  | keys =>
    cases domain' with
    | ots _ _ _ => exact absurd h Sum.inr_ne_inl
    | fors _ _ => exact absurd (Sum.inr.inj h) Sum.inr_ne_inl
    | surrogates => exact absurd (Sum.inr.inj (Sum.inr.inj h)) Sum.inr_ne_inl
    | keys => rfl

/-- The landed indices are at most `2^subtreeHeight`. -/
theorem card_landed_le : Fintype.card {index : Index // Landed index} ≤ 2 ^ subtreeHeight := by
  refine (Fintype.card_le_of_injective (fun index ↦ (⟨index.1.val, ?_⟩ : Fin (2 ^ subtreeHeight)))
    ?_).trans (Fintype.card_fin _).le
  · exact (landed_iff index.1).1 index.2
  · intro index index' h
    exact Subtype.ext (Fin.ext (Fin.mk.inj h))

/-- Below the top layer, a layer's tree and leaves lie in the kept subtree's bits. -/
theorem heightBelow_add_layerHeight_le (lay : Layer) (htop : lay.val ≠ 0) :
    heightBelow lay + layerHeight lay ≤ subtreeHeight := by
  rw [Completeness.layerHeight_of_ne_top lay htop, heightBelow, ← Nat.mul_succ]
  have hle := Completeness.heightBelow_le_subtree
  rw [Completeness.heightBelow_top] at hle
  refine le_trans (Nat.mul_le_mul_left _ ?_) hle
  have := lay.isLt
  omega

/-- A tree of the kept subtree with a kept leaf has at most `subtreeHeight` bits. -/
theorem treeBits_add_keptHeight_le (lay : Layer) :
    treeBits lay + keptHeight lay ≤ subtreeHeight := by
  rw [treeBits]
  by_cases htop : lay.val = 0
  · have hl : lay = topLayer := Fin.ext htop
    subst hl
    rw [Completeness.keptHeight_top]
    have h1 := Completeness.maxLayerHeight_add
    have h2 := Completeness.layerHeight_top
    have h3 := Params.subtreeHeight_le
    omega
  · rw [Completeness.keptHeight_of_ne_top lay htop]
    have := heightBelow_add_layerHeight_le lay htop
    omega

/-- **The hidden derivations are at most `numLayers · 2^subtreeHeight + 2^subtreeHeight ·
forsTrees + 2`.** -/
theorem domainCount_le_reachable :
    domainCount ≤ numLayers * 2 ^ subtreeHeight + (2 ^ subtreeHeight * forsTrees + (1 + 1)) := by
  refine (Fintype.card_le_of_injective _ hiddenIndex_injective).trans ?_
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_unit,
    Fintype.card_fin]
  refine Nat.add_le_add ?_ (Nat.add_le_add_right (Nat.mul_le_mul_right _ card_landed_le) _)
  calc (∑ lay : Layer, 2 ^ treeBits lay * 2 ^ keptHeight lay)
      ≤ ∑ _lay : Layer, 2 ^ subtreeHeight := by
        refine sum_le_sum fun lay _ ↦ ?_
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (treeBits_add_keptHeight_le lay)
    _ = numLayers * 2 ^ subtreeHeight := by rw [sum_const, card_univ, smul_eq_mul, Fintype.card_fin]

theorem two_pow_subtreeHeight_le : 2 ^ subtreeHeight ≤ 2 ^ 34 :=
  Nat.pow_le_pow_right (by decide) (Params.subtreeHeight_le.trans Params.totalHeight_le)

/-- **The hidden derivations are at most `2^40`.** -/
theorem domainCount_le : domainCount ≤ 2 ^ 40 := by
  refine domainCount_le_reachable.trans ?_
  have h1 := Nat.mul_le_mul numLayers_le_six two_pow_subtreeHeight_le
  have h2 := Nat.mul_le_mul two_pow_subtreeHeight_le (Params.forsTrees_le.trans numChains_eq.le)
  calc _ ≤ 6 * 2 ^ 34 + (2 ^ 34 * 36 + (1 + 1)) := Nat.add_le_add h1 (Nat.add_le_add_right h2 _)
    _ ≤ 2 ^ 40 := by norm_num

theorem derivationBlocks_le : derivationBlocks ≤ 1085 := by
  rw [derivationBlocks, shakeBytes, hashBytes_eq, numChains_eq]
  have h : max 36 (2 ^ forsHeight) ≤ 8192 :=
    max_le (by norm_num)
      ((Nat.pow_le_pow_right (by decide) Params.forsHeight_le).trans (by norm_num))
  omega

theorem chainSteps_le : chainSteps ≤ 2 ^ 51 :=
  (Nat.mul_le_mul domainCount_le derivationBlocks_le).trans (by norm_num)

theorem leafRounds_eq : leafRounds = 6 := by
  rw [leafRounds, hashBytes_eq, numChains_eq]

theorem chainLength_eq : chainLength = 16 := by
  rw [chainLength, winternitzBits_eq]
  norm_num

theorem leafCost_le : leafCost ≤ 1631 := by
  rw [leafCost, leafRounds_eq, chainLength_eq, numChains_eq]
  have := derivationBlocks_le
  omega

theorem keptHeight_topLayer_le : keptHeight topLayer ≤ 32 :=
  (Completeness.keptHeight_le topLayer).trans ((layerHeight_le topLayer).trans maxLayerHeight_le_32)

theorem keygenRoundBound_le : keygenRoundBound ≤ 2 ^ 43 := by
  rw [keygenRoundBound]
  have h1 := derivationBlocks_le
  have h2 : 2 ^ keptHeight topLayer * (leafCost + 1) ≤ 7009386627072 :=
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) keptHeight_topLayer_le)
      (Nat.succ_le_succ leafCost_le)).trans (by norm_num)
  have h3 : layerHeight topLayer - keptHeight topLayer ≤ 32 :=
    (Nat.sub_le _ _).trans ((layerHeight_le topLayer).trans maxLayerHeight_le_32)
  calc _ ≤ 8796093022208 := by omega
    _ = 2 ^ 43 := by norm_num

/-- **The size hypothesis holds**: `chainSteps + keygenRoundBound ≤ 2^52`. -/
theorem chainSteps_add_keygenRoundBound_le : chainSteps + keygenRoundBound ≤ 2 ^ 52 :=
  (Nat.add_le_add chainSteps_le keygenRoundBound_le).trans (by norm_num)

theorem two_pow_52_le : (2 : ℕ) ^ 52 ≤ 2 ^ 1599 :=
  pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- **The bad fraction of key generation, in numbers**: at most `2^104 / 2^511`. -/
theorem fraction_badTable_keygen_le :
    (#(univ.filter (BadTable keygenOf)) : ℝ≥0∞) / Fintype.card SlottedTable ≤
      ((2 ^ 104 : ℕ) : ℝ≥0∞) / 2 ^ 511 := by
  refine (fraction_badTable_keygen' (chainSteps_add_keygenRoundBound_le.trans two_pow_52_le)).trans
    ?_
  refine ENNReal.div_le_div_right (Nat.cast_le.2 ?_) _
  calc (chainSteps + keygenRoundBound) * (chainSteps + keygenRoundBound)
      ≤ 2 ^ 52 * 2 ^ 52 :=
        Nat.mul_le_mul chainSteps_add_keygenRoundBound_le chainSteps_add_keygenRoundBound_le
    _ = 2 ^ 104 := by norm_num

end leanSphincs.Quantum

namespace leanSphincs.Quantum

variable [Params]

/-- **The bad fraction of the seed stage, in numbers**: at most `2^102 / 2^511`, the size
hypothesis of `fraction_not_goodSeedStage_keccak` discharged by `chainSteps ≤ 2^51`. -/
theorem fraction_not_goodSeedStage_numeric :
    (#(univ.filter fun θ : SlottedTable ↦ ¬ GoodSeedStage θ) : ℝ≥0∞) /
        Fintype.card SlottedTable ≤
      ((2 ^ 102 : ℕ) : ℝ≥0∞) / 2 ^ 511 := by
  have h51 : (2 : ℕ) ^ 51 ≤ 2 ^ 1599 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  refine (fraction_not_goodSeedStage_keccak (chainSteps_le.trans h51)).trans ?_
  refine ENNReal.div_le_div_right (Nat.cast_le.2 ?_) _
  calc domainCount * derivationBlocks * (domainCount * derivationBlocks)
      ≤ 2 ^ 51 * 2 ^ 51 := Nat.mul_le_mul chainSteps_le chainSteps_le
    _ = 2 ^ 102 := by norm_num

end leanSphincs.Quantum
