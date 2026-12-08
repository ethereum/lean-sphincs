module

public import Quantum.KeccakSlots
public import Proof.Rpm.TwoHashes

@[expose] public section

/-!
# The honest table: leanSphincs's algorithms as functions of the permutation and the seed

Slice S2 of `quantum-security/qrpm-design.md` (§3.1, G1: the honest table), part 1 of 3. For a
fixed permutation the challenger is deterministic: key generation and signing are functions of
the permutation's sponge view `φ : Equiv.Perm SpongeState` and the 256-bit master seed. This file
defines the answers of the two hash oracles with a seed (`SeededHashes`), the evaluation of a
computation over the two hash oracles against those answers, and the pair view and seed as the
`HonestTable`, a seeded answering whose two hashes are the sponges over the view; the next two
files (`Quantum/HonestValues.lean`, `Quantum/HonestDisclosure.lean`) name the values and
positions. The values are defined over any `SeededHashes`, so that the public evaluation of the
seed stage (`Quantum/PublicEvaluation.lean`), which answers the seed derivations by fresh slots,
is a second instance of the same definitions.

* `SeededHashes`: an implementation `hashes` of the two oracles of the classical model
  (`SchemeHashSpec`: Keccak-256 of an input, and SHAKE256 of an input read to the bytes of a
  `ShakeRead`) in `Id` and a seed `seed`; `keccakValue L input`, `shakeValue L input read`, the
  two answers; `run L computation`: a computation over the two hashes evaluated against them.
  `run_oracleHash`, `run_tweakableHash`, `run_deriveSecrets`, `run_deriveKeys`,
  `run_sequenceFin`, `run_sequenceDep` evaluate the scheme's primitives.
* `viewHashes view`: the two hashes as sponges over a view: Keccak-256 of `input` is the sponge
  over `view` of the padded blocks of `input`, its first 256 rate bits; SHAKE256 of `input` read
  to `read.bytes` bytes is the squeeze of the sponge with the SHAKE padding, block by block
  (`squeezeReading`, `Quantum/KeccakSponge.lean`: block `i` of the output is the rate after `i`
  further permutations, a further permutation being a round on the zero block).
* `HonestTable`: a seeded answering with a sponge view `view` whose hashes are `viewHashes
  view` (`hashes_eq`); `ofView view seed` builds it, `keccakValue_eq`, `shakeValue_eq` unfold
  its hashes. The view is the permutation of the sponge state the classical algorithms see
  (`spongeView π` for the model's `π` on the Keccak state, `Quantum/KeccakSponge.lean`); the
  later slices put the decomposed permutation `spongePerm keys inner` of
  `Quantum/Decomposition.lean` in its place.
* `simulateQ_twoHashOverPermutation`: **the link to the game.** The classical scheme over the
  permutation (`Transfer.twoHashOverPermutation`, the two hashes as sponges over `π` through the
  model's `queryPermutation`, `Proof/Transfer/TwoHashes.lean`), simulated by any implementation
  that answers forward queries with `π`, returns `run L computation` when `L.view = spongeView
  π`. The proof is one induction over the computation, with the per-hash lemmas of
  `Quantum/KeccakSponge.lean` (`simulateQ_keccak256OverPermutation`,
  `simulateQ_shake256OverPermutation`) at the queries. So `simulateQ_rpmScheme_generateKeys`,
  `simulateQ_rpmScheme_sign`, `simulateQ_rpmScheme_verify`: the key generation, signer and
  verifier of the statement's scheme `Rpm.rpmScheme`, run against the fixed permutation, are the
  honest table's evaluations of the seeded algorithms (through `Rpm.rpmScheme_generateKeys`,
  `Rpm.rpmScheme_sign`, `Rpm.rpmScheme_verify` of `Proof/Rpm/TwoHashes.lean`, which write the
  statement's scheme as the two-hash scheme `Rpm.scheme` over the permutation).
* `cell L first input`: the sponge tail of a hash call, the cells of the rate key that the call's
  absorption reads (§3.2); `slotOf_cell_*`: the slot parser of `Quantum/KeccakSlots.lean` reads
  the honest calls off their cells, at the table's public key (stated in
  `Quantum/HonestValues.lean`, where the public key is defined). The further cells of a SHAKE256
  call read to more than one block, the squeeze cells, are the subject of slice S3.

The scheme's seeded algorithms (`Seeded.keygenFromSeed`, `Seeded.sign`,
`Proof/Generic/Definitions.lean`) are written over any monad with the two hash oracles, so no
second copy of the algorithms is needed: the table evaluates the statement's own definitions.

**Status.** This file states no security bound. It is the deterministic bookkeeping of the honest
party that the hiding hybrid (slice S3) and the event classification (slice S4) are stated over.
-/

open OracleComp OracleSpec leanSphincs.Model
open leanSphincs.Keccak (padFirst shakePadFirst)
open leanSphincs.Model (KeccakState)
open leanSphincs.Transfer (twoHashOverPermutation keccak256OverPermutation
  shake256OverPermutation)

namespace leanSphincs.Quantum

variable [Params]

/-- **A seeded answering of the two hashes**: an implementation of the classical model's two
oracles in `Id` (`SchemeHashSpec = HashSpec + ShakeCallSpec`: a Keccak-256 query `.inl input`
and a SHAKE256 query `.inr (input, read)`, read to `read.bytes` bytes) and a master seed. The
honest values (`Quantum/HonestValues.lean`) are functions of it. The honest table below is one
instance, with the two hashes as sponges over a permutation; the public evaluation of the seed
stage (`Quantum/PublicEvaluation.lean`), with the seed derivations answered by fresh slots, is
another. -/
structure SeededHashes where
  /-- The answers of the two hashes. -/
  hashes : QueryImpl SchemeHashSpec Id
  /-- The master seed `S`. -/
  seed : MasterSeed

namespace SeededHashes

variable (L : SeededHashes)

/-! ## The two hashes -/

/-- **Keccak-256**: the answer to a `.inl` query. -/
def keccakValue (input : HashInput) : HashOutput := (L.hashes (.inl input)).run

/-- **SHAKE256, read to the bytes of `read`**: the answer to a `.inr` query. The bytes after
`read.bytes` of the `ShakeOutput` are not read by the scheme. -/
def shakeValue (input : HashInput) (read : ShakeRead) : ShakeOutput :=
  (L.hashes (.inr (input, read))).run

/-- **The evaluation of a computation over the two hashes** against the answers: every query is
answered by `hashes`. -/
def run {α : Type} (computation : OracleComp SchemeHashSpec α) : α :=
  (simulateQ L.hashes computation).run

theorem run_pure {α : Type} (value : α) : L.run (pure value) = value :=
  rfl

theorem run_bind {α β : Type} (computation : OracleComp SchemeHashSpec α)
    (continuation : α → OracleComp SchemeHashSpec β) :
    L.run (computation >>= continuation) = L.run (continuation (L.run computation)) := by
  simp only [run, simulateQ_bind]
  rfl

theorem run_map {α β : Type} (function : α → β) (computation : OracleComp SchemeHashSpec α) :
    L.run (function <$> computation) = function (L.run computation) := by
  rw [map_eq_bind_pure_comp, run_bind]
  rfl

theorem run_ite {α : Type} (condition : Prop) [Decidable condition]
    (computation computation' : OracleComp SchemeHashSpec α) :
    L.run (if condition then computation else computation') =
      if condition then L.run computation else L.run computation' := by
  split_ifs <;> rfl

theorem run_dite {α : Type} (condition : Prop) [Decidable condition]
    (computation : condition → OracleComp SchemeHashSpec α)
    (computation' : ¬ condition → OracleComp SchemeHashSpec α) :
    L.run (if h : condition then computation h else computation' h) =
      if h : condition then L.run (computation h) else L.run (computation' h) := by
  split_ifs <;> rfl

/-- A Keccak-256 query of the scheme, through its `HasQuery HashSpec` capability on the two
oracles, is answered by `keccakValue`. -/
theorem run_oracleHash (input : HashInput) :
    L.run (Concrete.oracleHash input : OracleComp SchemeHashSpec HashOutput) =
      L.keccakValue input :=
  rfl

/-- A SHAKE256 derivation of the scheme, read to the bytes of `read`, is answered by
`shakeValue`. -/
theorem run_deriveSecrets (read : ShakeRead) (parameter : PublicParameter)
    (domain : KeygenDomain) (seed : MasterSeed) :
    L.run (deriveSecrets read parameter domain seed : OracleComp SchemeHashSpec ShakeOutput) =
      L.shakeValue (keygenHashInput parameter domain seed) read :=
  rfl

/-- The key derivation: SHAKE256 at `keyTag` and the `.keys` address, read to `n + 32` bytes. -/
theorem run_deriveKeys (seed : MasterSeed) :
    L.run (deriveKeys seed : OracleComp SchemeHashSpec ShakeOutput) =
      L.shakeValue (keygenHashInput keyTag .keys seed) .keys :=
  rfl

/-- A tweakable hash `Th(P, tw, M)`: the first `n` bytes of Keccak-256 of its input. -/
theorem run_tweakableHash (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    L.run (Concrete.tweakableHash parameter domain payload : OracleComp SchemeHashSpec Digest) =
      truncateHash (L.keccakValue (tweakableHashInput parameter domain payload)) :=
  rfl

/-- `sequenceFin` runs its computations in index order; against a deterministic table its result
is the function of their results. -/
theorem run_sequenceFin {α : Type} :
    ∀ {n : ℕ} (computation : Fin n → OracleComp SchemeHashSpec α),
      L.run (Concrete.sequenceFin computation) = fun i ↦ L.run (computation i)
  | 0, _ => funext fun i ↦ i.elim0
  | n + 1, computation => by
    simp only [Concrete.sequenceFin, run_bind, run_pure]
    rw [run_sequenceFin fun index : Fin n ↦ computation index.succ]
    funext i
    refine Fin.cases rfl (fun _ ↦ rfl) i

/-- `sequenceDep` runs its computations from index `0` up and stops at the first `none`; against
a deterministic table it returns the function of their results when none is `none`. -/
theorem run_sequenceDep :
    ∀ {n : ℕ} {α : Fin n → Type}
      (computation : (i : Fin n) → OracleComp SchemeHashSpec (Option (α i))),
      L.run (Concrete.sequenceDep computation) =
        if h : ∀ i, (L.run (computation i)).isSome then
          some fun i ↦ (L.run (computation i)).get (h i)
        else none
  | 0, _, _ => by
    simp only [Concrete.sequenceDep, run_pure]
    rw [dite_eq_left (fun i ↦ i.elim0)]
    congr
    funext i
    exact i.elim0
  | n + 1, α, computation => by
    simp only [Concrete.sequenceDep, run_bind]
    cases hhead : L.run (computation 0) with
    | none =>
      rw [run_pure, dite_eq_right]
      intro h
      have := h 0
      rw [hhead, Option.isSome_none] at this
      exact Bool.false_ne_true this
    | some head =>
      simp only [run_bind]
      rw [run_sequenceDep fun i ↦ computation i.succ]
      by_cases htail : ∀ i : Fin n, (L.run (computation i.succ)).isSome
      · rw [dite_eq_left htail]
        have hall : ∀ i : Fin (n + 1), (L.run (computation i)).isSome := by
          intro i
          refine Fin.cases ?_ (fun j ↦ htail j) i
          rw [hhead]
          rfl
        rw [dite_eq_left hall]
        show some _ = some _
        congr
        funext i
        refine Fin.cases ?_ (fun j ↦ rfl) i
        simp only [Fin.cases_zero]
        rw [Option.get_of_mem _ hhead]
      · rw [dite_eq_right htail, dite_eq_right]
        · rfl
        intro h
        exact htail fun i ↦ h i.succ

/-- `sequenceLayers` is `sequenceDep` over the layers. -/
theorem run_sequenceLayers {α : Layer → Type}
    (computation : (lay : Layer) → OracleComp SchemeHashSpec (Option (α lay))) :
    L.run (Concrete.sequenceLayers computation) =
      if h : ∀ lay, (L.run (computation lay)).isSome then
        some fun lay ↦ (L.run (computation lay)).get (h lay)
      else none :=
  L.run_sequenceDep computation

end SeededHashes

/-! ## The honest table -/

/-- **The two hashes over a sponge view**: Keccak-256 of `input` is the sponge over `view` of
the padded blocks of `input`, its first 256 rate bits, read as the classical model reads a digest
(`keccakReading_keccak256With`); SHAKE256 of `input` read to `read.bytes` bytes is the squeeze
of the sponge over `view` of the blocks of `input` with the SHAKE padding, read as the classical
model reads the bytes (`squeezeReading`, `shakeReading_shake256With`). -/
def viewHashes (view : Equiv.Perm SpongeState) : QueryImpl SchemeHashSpec Id
  | .inl input =>
    pure (rateOutput hashOutputBits (by decide) (spongeOutput view (blocks padFirst input)))
  | .inr (input, read) => pure (squeezeReading view (blocks shakePadFirst input) read.bytes)

/-- **The honest table**: the permutation of the sponge state that the honest algorithms see
(`view`) and the master seed (`seed`), with the two hashes answered as sponges over the view
(`viewHashes`). Key generation and signing are functions of the two (design note §3.1). -/
structure HonestTable extends SeededHashes where
  /-- The permutation of the sponge state: the model's `π` viewed on `RateBits × CapacityBits`
  (`spongeView π`), or the decomposed permutation of the later slices. -/
  view : Equiv.Perm SpongeState
  /-- The two hashes are the sponges over the view. -/
  hashes_eq : hashes = viewHashes view

namespace HonestTable

open SeededHashes

/-- The honest table of a view and a seed. -/
def ofView (view : Equiv.Perm SpongeState) (seed : MasterSeed) : HonestTable :=
  ⟨⟨viewHashes view, seed⟩, view, rfl⟩

theorem ofView_view (view : Equiv.Perm SpongeState) (seed : MasterSeed) :
    (ofView view seed).view = view :=
  rfl

theorem ofView_seed (view : Equiv.Perm SpongeState) (seed : MasterSeed) :
    (ofView view seed).seed = seed :=
  rfl

theorem ofView_hashes (view : Equiv.Perm SpongeState) (seed : MasterSeed) :
    (ofView view seed).hashes = viewHashes view :=
  rfl

variable (L : HonestTable)

/-- **Keccak-256 over the view**: the sponge over `view` of the padded blocks of `input`, its
first `hashOutputBits = 256` rate bits. -/
theorem keccakValue_eq (input : HashInput) :
    L.keccakValue input =
      rateOutput hashOutputBits (by decide) (spongeOutput L.view (blocks padFirst input)) := by
  rw [SeededHashes.keccakValue, L.hashes_eq]
  rfl

/-- **SHAKE256 over the view, read to the bytes of `read`**: the squeeze of the sponge over
`view` of the blocks of `input` with the SHAKE padding. -/
theorem shakeValue_eq (input : HashInput) (read : ShakeRead) :
    L.shakeValue input read = squeezeReading L.view (blocks shakePadFirst input) read.bytes := by
  rw [SeededHashes.shakeValue, L.hashes_eq]
  rfl

/-! ## The link to the game -/

/-- The two hashes of the statement's scheme over the model's permutation: Keccak-256 read
through `Rpm.keccakReading`, SHAKE256 read to the bytes of the call's `ShakeRead` through
`Rpm.shakeReading` (`Rpm.schemeOverPermutation`, `Proof/Rpm/TwoHashes.lean`). -/
abbrev rpmHashes : QueryImpl SchemeHashSpec (OracleComp RandomPermutationOracles) :=
  twoHashOverPermutation Rpm.keccakReading ShakeRead.bytes fun _ ↦ Rpm.shakeReading

section Simulation

variable {r : Type → Type} [Monad r] [LawfulMonad r]
  (impl : QueryImpl RandomPermutationOracles r) (π : Equiv.Perm KeccakState)
  (himpl : ∀ s, impl (.inr (.forward s)) = pure (π s)) (hview : L.view = spongeView π)

include himpl hview

/-- A Keccak-256 query of the scheme over the permutation, simulated by `impl`, is
`keccakValue`. -/
theorem simulateQ_rpmHashes_inl (input : HashInput) :
    simulateQ impl (rpmHashes (.inl input)) = pure (L.keccakValue input) := by
  show simulateQ impl (Rpm.keccakReading <$> keccak256OverPermutation input) = _
  rw [simulateQ_map, simulateQ_keccak256OverPermutation π impl himpl, map_pure,
    Equiv.apply_symm_apply, keccakValue_eq, hview]

/-- A SHAKE256 query of the scheme over the permutation, simulated by `impl`, is `shakeValue`. -/
theorem simulateQ_rpmHashes_inr (input : HashInput) (read : ShakeRead) :
    simulateQ impl (rpmHashes (.inr (input, read))) = pure (L.shakeValue input read) := by
  show simulateQ impl ((fun bytes : Vector UInt8 read.bytes ↦ Rpm.shakeReading bytes.toList) <$>
    shake256OverPermutation input read.bytes) = _
  rw [simulateQ_map, simulateQ_shake256OverPermutation π impl himpl, map_pure,
    shakeReading_shake256With, shakeValue_eq, hview]

/-- **The scheme over the permutation, run against `π`, is the honest table's evaluation.** A
computation over the two hashes, each hash answered as a sponge over the model's permutation
(`rpmHashes`), simulated by any implementation answering forward queries with `π`, returns
`run L computation`, for the table whose view is `spongeView π`. -/
theorem simulateQ_rpmHashes {α : Type} (computation : OracleComp SchemeHashSpec α) :
    simulateQ impl (simulateQ rpmHashes computation) = pure (L.run computation) := by
  induction computation using OracleComp.inductionOn with
  | pure value => rw [simulateQ_pure, simulateQ_pure, run_pure]
  | query_bind t continuation ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind]
    have hrun : L.run (liftM (OracleSpec.query t) >>= continuation) =
        L.run (continuation (L.hashes t).run) := by
      rw [run_bind]
      rfl
    rw [hrun]
    cases t with
    | inl input =>
      rw [simulateQ_rpmHashes_inl L impl π himpl hview, pure_bind, ih]
      rfl
    | inr call =>
      rw [simulateQ_rpmHashes_inr L impl π himpl hview, pure_bind, ih]
      rfl

/-- **Key generation of the statement's scheme** (`Rpm.rpmScheme`), run against `π`, returns the
honest table's evaluation of `Seeded.keygenFromSeed`. -/
theorem simulateQ_rpmScheme_generateKeys (seed : MasterSeed) :
    simulateQ impl (Rpm.rpmScheme.generateKeys seed) =
      pure (L.run (Seeded.keygenFromSeed seed : OracleComp SchemeHashSpec _)) := by
  rw [Rpm.rpmScheme_generateKeys]
  exact L.simulateQ_rpmHashes impl π himpl hview _

/-- **The signer of the statement's scheme**, run against `π`, returns the honest table's
evaluation of `Seeded.sign`. -/
theorem simulateQ_rpmScheme_sign (secretKey : Seeded.SecretKey) (message : Message) :
    simulateQ impl (Rpm.rpmScheme.sign secretKey message) =
      pure (L.run (Seeded.sign secretKey message : OracleComp SchemeHashSpec _)) := by
  rw [Rpm.rpmScheme_sign]
  exact L.simulateQ_rpmHashes impl π himpl hview _

/-- **The verifier of the statement's scheme**, run against `π`, returns the honest table's
evaluation of `Concrete.verify` over Keccak-256 alone. -/
theorem simulateQ_rpmScheme_verify (publicKey : PublicKey) (message : Message)
    (signature : Signature) :
    simulateQ impl (Rpm.rpmScheme.verify publicKey message signature) =
      pure (L.run (simulateQ Rpm.keccakOnly (Concrete.verify publicKey message signature :
        OracleComp HashSpec Bool))) := by
  rw [Rpm.rpmScheme_verify]
  exact L.simulateQ_rpmHashes impl π himpl hview _

end Simulation

/-! ## The cells of a hash call -/

/-- **The cells of a hash call's absorption**: the sponge tail of its padded blocks over the view,
one cell of the rate key per absorbed block (§3.2). The last cell is the one whose output is the
hash value, or the first block of a SHAKE256 output. -/
def cell (first : UInt8) (input : HashInput) : List RateBits :=
  spongeTail L.view (blocks first input)

/-- Two Keccak-256 calls with the same cells have the same input. -/
theorem cell_injective {first first' : UInt8} (hfirst : first ≠ 0) (hfirst' : first' ≠ 0)
    {input input' : HashInput} (h : L.cell first input = L.cell first' input') :
    first = first' ∧ input = input' :=
  spongeTail_blocks_injective L.view hfirst hfirst' h

end HonestTable

end leanSphincs.Quantum
