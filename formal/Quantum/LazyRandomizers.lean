module

public import Quantum.PublicEvaluation
public import Quantum.PrfStage

@[expose] public section

/-!
# The lazy randomizers: the challenger that draws the randomizers from fresh slots

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), part 8: the lazy challenger of the
`SK.prf` stage. The key-level view lemma at `prfReparam` (`Quantum/PrfStage.lean`) asks for the
challenger's run to be a function of the public part `PrfPublic`, which holds no `SK.prf`. The
honest challenger's run is not: its randomizer `PRF_msg(SK.prf, P, M')` is a hash at an input
holding `SK.prf`. The lazy challenger draws, for every message, the randomizer from a fresh
slot instead (`RandomizerSlots`, uniform and ignored by the honest game), and reads nothing of
`SK.prf`: its implementation of the two hashes answers a Keccak-256 input *shaped* as a
randomizer input, whatever its first `32` bytes, by the first `256` bits of the slot of the
message the input names (a slot is a rate, like the output rate of a randomizer call).
This file defines the lazy implementation as a function of `PrfPublic`, shows that the honest
algorithms read `SK.prf` nowhere else (so that the lazy challenger may run them with `SK.prf`
zeroed), and proves the transfer: against a table whose randomizer of a message is the slot
(which the exchange of `rateKey` at the randomizer cells' positions, a later part, arranges),
and whose other answers to the queries of key generation and of the signature are the lazy
implementation's, the lazy keys and signature are the honest ones.

* **Randomizer inputs by their shape.** `randomizerLength`, `128` bytes; `randomizerOf
  parameter input`: the message an input of that length with `parameter` at bytes `32` to `49`
  names, in its last `36` bytes, its first `32` bytes unread; `randomizerOf_randomizerHashInput`:
  a randomizer input names its message whatever its `SK.prf` bytes;
  `derivationOf_randomizerHashInput`: it names no derivation.
* **The lazy implementation.** `toPublicTable p prf`: the public part of the `SK.prf` stage as
  a public table of the seed stage, with `prf` as `SK.prf` in the key slot
  (`toPublicTable_prfReparam`: at the table's own `SK.prf`, the seed stage's public table with
  `capacityKeyIn` exchanged at the cells of `SK.prf`); `lazyHashesOf P slots`: `publicHashes P`
  with the randomizer-shaped Keccak-256 inputs answered by the slots; `lazyHashes p slots :=
  lazyHashesOf (toPublicTable p 0) slots`, a function of `PrfPublic`, whose key derivation has
  zero `SK.prf` bytes; `lazyRun`; `lazyTable p slots seed`, the lazy implementation as a seeded
  answering, with its key derivation, parameter and secrets those of the public table
  (`lazyTable_keysOutput`, `lazyTable_parameter`, `lazyTable_secrets`), its `SK.prf` zero
  (`lazyTable_prf`) and its randomizers the slots (`lazyTable_keccakValue_of_randomizerOf`,
  `lazyTable_walkOutput`).
* **The honest algorithms read `SK.prf` in the randomizer only.** `updatePrf sk prf'`, the
  secret key with another randomizer key; `signAttempt_updatePrf`, `signDigestLoop_updatePrf`,
  `signLayer_updatePrf`: the attempts, the digest loop and the layers are the same computations;
  `run_sign_updatePrf`: signing with another `SK.prf` gives the same signature when the two
  randomizer inputs are answered alike. `keygenRest parameter seed prf`, the rest of key
  generation after the key derivation; `keygenFromSeed_eq`: key generation is the key derivation
  followed by the rest, with `SK.prf` read off the derivation and stored;
  `run_keygenRest_updatePrf`: the rest stores `SK.prf` and reads nothing of it;
  `run_keygenFromSeed_eq_keygenRest`.
* **The transfer.** `lazyTable_keys_eq`: when the table's parameter is the public parameter
  and the lazy implementation answers the queries of the rest of key generation as the table
  does, the lazy public key is the table's and the lazy secret key is the table's with `SK.prf`
  zeroed; `lazyTable_signature_eq`: when moreover the lazy implementation answers the queries
  of the table's signing of a message as the table does (the randomizer query included, so the
  slot holds the table's randomizer), the lazy signature of the message is the table's.

**What is not here.** The table against which the transfer is applied: the honest table with
`rateKey` exchanged, at the positions of the signed messages' randomizer cells, with the slots
(a bijection for every list of messages, after which the honest randomizers of those messages
are the slots when the positions are distinct); the conditions on the queries of key generation
and of the signatures relative to the signed messages, and their bad fraction; and the
comparison of the honest and the lazy challengers at the level of the game (identical until the
positions collide), which is where the adversary's adaptive choice of messages enters.

**Status.** This file states no security bound: it is an implementation of the two hashes and
its agreement with a table's on explicit conditions. No theorem concludes
`QuantumStronglyUnforgeableRpm` at this stage.
-/

open OracleComp OracleSpec
open leanSphincs.Keccak (rate padFirst shakePadFirst padBlock)

universe u v

namespace leanSphincs.Quantum

variable [Params]

/-! ## Randomizer inputs by their shape -/

/-- The length of a randomizer input `SK.prf ‖ P ‖ M'`: `128` bytes. -/
def randomizerLength : ℕ := 32 + hashBytes + 78

theorem randomizerLength_eq : randomizerLength = 128 := by rw [randomizerLength, hashBytes_eq]

/-- **The message a randomizer-shaped input names**: an input of `128` bytes whose bytes `32`
to `49` hold `parameter` names the message in its last `36` bytes; its first `32` bytes (where a
randomizer input holds `SK.prf`) are not read. -/
def randomizerOf (parameter : PublicParameter) (input : HashInput) : Option Message :=
  if input.length = randomizerLength ∧
      parameterOfBytes ((input.drop 32).take hashBytes) = parameter then
    some (messageOfBytes ((input.drop (32 + hashBytes + 42)).take 36))
  else none

theorem randomizerOf_of_length_ne (parameter : PublicParameter) {input : HashInput}
    (h : input.length ≠ randomizerLength) : randomizerOf parameter input = none := by
  rw [randomizerOf, ite_eq_right fun h' ↦ h h'.1]

theorem length_bytesLE_prf (prf : HashOutput) : (bytesLE 32 prf).length = 32 := by
  show (List.ofFn _).length = 32
  rw [List.length_ofFn]

theorem length_messageContext : messageContext.length = 40 := by
  have h := length_framedMessage 0
  rw [framedMessage, List.length_append, List.length_append, length_bytesLE_message] at h
  simp only [List.length_cons, List.length_nil] at h
  omega

/-- A randomizer input names its message, whatever its `SK.prf` bytes. -/
theorem randomizerOf_randomizerHashInput (prf : HashOutput) (parameter : PublicParameter)
    (message : Message) :
    randomizerOf parameter (randomizerHashInput prf parameter message) = some message := by
  have hfront : (bytesLE 32 prf ++ bytesLE hashBytes parameter ++ [0, 40] ++
      messageContext).length = 32 + hashBytes + 42 := by
    simp only [List.length_append, length_bytesLE_prf, length_bytesLE_parameter,
      length_messageContext, List.length_cons, List.length_nil]
  have hinput : randomizerHashInput prf parameter message =
      (bytesLE 32 prf ++ bytesLE hashBytes parameter ++ [0, 40] ++ messageContext) ++
        bytesLE 36 message := by
    rw [randomizerHashInput, framedMessage]
    simp only [List.append_assoc]
  have hcond : (randomizerHashInput prf parameter message).length = randomizerLength ∧
      parameterOfBytes (((randomizerHashInput prf parameter message).drop 32).take hashBytes) =
        parameter := by
    refine ⟨length_randomizerHashInput _ _ _, ?_⟩
    rw [randomizerHashInput, List.append_assoc, List.drop_left' (length_bytesLE_prf prf),
      List.take_left' (length_bytesLE_parameter parameter), parameterOfBytes_bytesLE]
  rw [randomizerOf, ite_eq_left hcond, hinput, List.drop_left' hfront,
    List.take_of_length_le (by rw [length_bytesLE_message]), messageOfBytes_bytesLE]

/-- A randomizer input names no derivation (its length differs). -/
theorem derivationOf_randomizerHashInput (parameter' : PublicParameter) (prf : HashOutput)
    (parameter : PublicParameter) (message : Message) :
    derivationOf parameter' (randomizerHashInput prf parameter message) = none :=
  derivationOf_of_length_ne _ (by rw [length_randomizerHashInput, hashBytes_eq]; decide)

/-! ## The lazy implementation -/

/-- **The public part of the `SK.prf` stage as a public table of the seed stage**, with the
bytes `prf` as `SK.prf` in the key slot. -/
def toPublicTable (p : PrfPublic) (prf : HashOutput) : PublicTable :=
  (p.1, p.2.1, keySlotSplit.symm (p.2.2.2.1.1, prf, p.2.2.2.1.2), p.2.2.2.2)

/-- At the table's `SK.prf`, the public table of its `SK.prf` stage is that of its seed stage
with `capacityKeyIn` exchanged at the cells of `SK.prf`. -/
theorem toPublicTable_prfReparam (θ : PrfTable) :
    toPublicTable (prfReparam θ).1 (prfReparam θ).2.1 =
      ((prfReparam θ).1.1, (prfReparam θ).1.2.1, (seedStage θ.1).2.1, (seedStage θ.1).2.2) := by
  rw [toPublicTable, ← keySlot_seedStage_eq, prfReparam_otherSlots]

theorem publicParameter_toPublicTable (p : PrfPublic) (prf : HashOutput) :
    publicParameter (toPublicTable p prf) = (bitsEquiv publicParameterBits).symm p.2.2.2.1.1 := by
  rw [publicParameter, toPublicTable, slotParameter_eq_keySlotSplit, Equiv.apply_symm_apply]

/-- **The randomizer slots**: a fresh rate per message, drawn uniformly; a randomizer is read
off its first `256` bits, as off the output rate of its call. -/
abbrev RandomizerSlots : Type := Message → RateBits

/-- **The lazy implementation over a public table**: a Keccak-256 input shaped as a randomizer
input at the public parameter is answered by the slot of the message it names, whatever its first
`32` bytes; every other query as by `publicHashes`. -/
def lazyHashesOf (P : PublicTable) (slots : RandomizerSlots) : QueryImpl SchemeHashSpec Id
  | .inl input =>
    (randomizerOf (publicParameter P) input).elim (publicHashes P (.inl input))
      fun message ↦ pure (rateOutput hashOutputBits (by decide) (slots message))
  | .inr pair => publicHashes P (.inr pair)

theorem lazyHashesOf_inl_of_randomizerOf_eq_some (P : PublicTable) (slots : RandomizerSlots)
    {input : HashInput} {message : Message}
    (h : randomizerOf (publicParameter P) input = some message) :
    lazyHashesOf P slots (.inl input) =
      pure (rateOutput hashOutputBits (by decide) (slots message)) := by
  rw [lazyHashesOf, h, Option.elim_some]

theorem lazyHashesOf_inl_of_randomizerOf_eq_none (P : PublicTable) (slots : RandomizerSlots)
    {input : HashInput} (h : randomizerOf (publicParameter P) input = none) :
    lazyHashesOf P slots (.inl input) = publicHashes P (.inl input) := by
  rw [lazyHashesOf, h, Option.elim_none]

theorem lazyHashesOf_inr (P : PublicTable) (slots : RandomizerSlots)
    (pair : HashInput × ShakeRead) :
    lazyHashesOf P slots (.inr pair) = publicHashes P (.inr pair) :=
  rfl

/-- **The lazy implementation of the `SK.prf` stage**: over the public table with zero `SK.prf`
bytes, a function of the public part of the stage. -/
def lazyHashes (p : PrfPublic) (slots : RandomizerSlots) : QueryImpl SchemeHashSpec Id :=
  lazyHashesOf (toPublicTable p 0) slots

/-- **The lazy evaluation** of a computation over the two hashes. -/
def lazyRun (p : PrfPublic) (slots : RandomizerSlots) {α : Type}
    (computation : OracleComp SchemeHashSpec α) : α :=
  (simulateQ (lazyHashes p slots) computation).run

/-- **The lazy table**: the lazy implementation as a seeded answering. -/
def lazyTable (p : PrfPublic) (slots : RandomizerSlots) (seed : MasterSeed) : SeededHashes :=
  ⟨lazyHashes p slots, seed⟩

theorem lazyTable_run (p : PrfPublic) (slots : RandomizerSlots) (seed : MasterSeed) {α : Type}
    (computation : OracleComp SchemeHashSpec α) :
    (lazyTable p slots seed).run computation = lazyRun p slots computation :=
  rfl

/-- The SHAKE256 answers of the lazy table are the public table's. -/
theorem lazyTable_shakeValue (p : PrfPublic) (slots : RandomizerSlots) (seed : MasterSeed)
    (input : HashInput) (read : ShakeRead) :
    (lazyTable p slots seed).shakeValue input read =
      (publicTable (toPublicTable p 0) seed).shakeValue input read := by
  rw [SeededHashes.shakeValue, SeededHashes.shakeValue]
  change (lazyHashesOf (toPublicTable p 0) slots (.inr (input, read))).run = _
  rw [lazyHashesOf_inr]
  rfl

theorem lazyTable_keysOutput (p : PrfPublic) (slots : RandomizerSlots) (seed : MasterSeed) :
    (lazyTable p slots seed).keysOutput = (publicTable (toPublicTable p 0) seed).keysOutput := by
  rw [SeededHashes.keysOutput, SeededHashes.keysOutput, lazyTable_shakeValue]
  rfl

theorem lazyTable_parameter (p : PrfPublic) (slots : RandomizerSlots) (seed : MasterSeed) :
    (lazyTable p slots seed).parameter = publicParameter (toPublicTable p 0) := by
  rw [SeededHashes.parameter, lazyTable_keysOutput, ← SeededHashes.parameter,
    publicTable_parameter]

/-- The lazy table's `SK.prf` is zero. -/
theorem lazyTable_prf (p : PrfPublic) (slots : RandomizerSlots) (seed : MasterSeed) :
    (lazyTable p slots seed).prf = 0 := by
  rw [SeededHashes.prf, lazyTable_keysOutput, publicTable_keysOutput, ← slotPrf,
    slotPrf_eq_keySlotSplit, toPublicTable, Equiv.apply_symm_apply]

theorem lazyTable_secrets (p : PrfPublic) (slots : RandomizerSlots) (seed : MasterSeed)
    (read : ShakeRead) (domain : KeygenDomain) :
    (lazyTable p slots seed).secrets read domain =
      (publicTable (toPublicTable p 0) seed).secrets read domain := by
  rw [SeededHashes.secrets, SeededHashes.secrets, lazyTable_parameter, publicTable_parameter,
    lazyTable_shakeValue]
  rfl

/-- **A randomizer-shaped Keccak-256 input is answered by the slot of its message.** -/
theorem lazyTable_keccakValue_of_randomizerOf (p : PrfPublic) (slots : RandomizerSlots)
    (seed : MasterSeed) {input : HashInput} {message : Message}
    (h : randomizerOf (publicParameter (toPublicTable p 0)) input = some message) :
    (lazyTable p slots seed).keccakValue input =
      rateOutput hashOutputBits (by decide) (slots message) := by
  rw [SeededHashes.keccakValue]
  change (lazyHashes p slots (.inl input)).run = _
  rw [lazyHashes, lazyHashesOf_inl_of_randomizerOf_eq_some _ _ h]
  rfl

/-- **The randomizer of the lazy table is its slot.** -/
theorem lazyTable_walkOutput (p : PrfPublic) (slots : RandomizerSlots) (seed : MasterSeed)
    (message : Message) :
    (lazyTable p slots seed).walkOutput message =
      rateOutput hashOutputBits (by decide) (slots message) := by
  rw [SeededHashes.walkOutput, lazyTable_parameter,
    lazyTable_keccakValue_of_randomizerOf _ _ _ (randomizerOf_randomizerHashInput _ _ _)]

/-! ## The signing algorithm reads `SK.prf` in the randomizer only -/

section prf

/-- The secret key with the randomizer key `prf'`. -/
def updatePrf (sk : Seeded.SecretKey) (prf' : HashOutput) : Seeded.SecretKey :=
  { sk with prf := prf' }

theorem updatePrf_seed (sk : Seeded.SecretKey) (prf' : HashOutput) :
    (updatePrf sk prf').seed = sk.seed := rfl

theorem updatePrf_parameter (sk : Seeded.SecretKey) (prf' : HashOutput) :
    (updatePrf sk prf').parameter = sk.parameter := rfl

theorem updatePrf_root (sk : Seeded.SecretKey) (prf' : HashOutput) :
    (updatePrf sk prf').root = sk.root := rfl

theorem updatePrf_prf (sk : Seeded.SecretKey) (prf' : HashOutput) :
    (updatePrf sk prf').prf = prf' := rfl

theorem updatePrf_kept (sk : Seeded.SecretKey) (prf' : HashOutput) :
    (updatePrf sk prf').kept = sk.kept := rfl

theorem updatePrf_surrogates (sk : Seeded.SecretKey) (prf' : HashOutput) :
    (updatePrf sk prf').surrogates = sk.surrogates := rfl

/-- The attempts, the digest loop and the layers read the key's parameter, root, seed, kept
nodes and surrogates, never `SK.prf`. -/
theorem signAttempt_updatePrf (sk : Seeded.SecretKey) (prf' : HashOutput) (message : Message)
    (randomness : Randomness) :
    (Seeded.signAttempt (updatePrf sk prf') message randomness : OracleComp SchemeHashSpec _) =
      Seeded.signAttempt sk message randomness :=
  rfl

theorem signDigestLoop_updatePrf (sk : Seeded.SecretKey) (prf' : HashOutput)
    (message : Message) : ∀ (attempts : ℕ) (randomness : Randomness),
      (Seeded.signDigestLoop (updatePrf sk prf') message attempts randomness :
        OracleComp SchemeHashSpec _) =
        Seeded.signDigestLoop sk message attempts randomness
  | 0, _ => rfl
  | attempts + 1, randomness => by
    simp only [Seeded.signDigestLoop, signAttempt_updatePrf,
      signDigestLoop_updatePrf sk prf' message attempts]

theorem signLayer_updatePrf (sk : Seeded.SecretKey) (prf' : HashOutput) (index : Index)
    (lay : Layer) :
    (Seeded.signLayer (updatePrf sk prf') index lay : OracleComp SchemeHashSpec _) =
      Seeded.signLayer sk index lay :=
  rfl

variable (L : SeededHashes)

theorem run_deriveRandomizer' (prf : HashOutput) (parameter : PublicParameter)
    (message : Message) :
    L.run (deriveRandomizer prf parameter message : OracleComp SchemeHashSpec _) =
      truncateHashBE (L.keccakValue (randomizerHashInput prf parameter message)) :=
  rfl

/-- **Signing with another randomizer key** gives the same signature when the two randomizer
inputs are answered alike: `SK.prf` is read in the randomizer only. -/
theorem run_sign_updatePrf (sk : Seeded.SecretKey) (prf' : HashOutput) (message : Message)
    (hrandomizer : L.keccakValue (randomizerHashInput prf' sk.parameter message) =
      L.keccakValue (randomizerHashInput sk.prf sk.parameter message)) :
    L.run (Seeded.sign (updatePrf sk prf') message : OracleComp SchemeHashSpec _) =
      L.run (Seeded.sign sk message) := by
  have hbase : L.run (deriveRandomizer prf' sk.parameter message : OracleComp SchemeHashSpec _) =
      L.run (deriveRandomizer sk.prf sk.parameter message) := by
    rw [run_deriveRandomizer', run_deriveRandomizer', hrandomizer]
  simp only [Seeded.sign, updatePrf_prf, updatePrf_parameter, updatePrf_root, updatePrf_seed,
    signDigestLoop_updatePrf, signLayer_updatePrf, SeededHashes.run_bind]
  rw [hbase]

end prf

/-! ## Key generation stores `SK.prf` -/

/-- **The rest of key generation** after the key derivation: the surrogates, the kept nodes and
the root at `parameter`, returning the keys with the randomizer key `prf`. -/
def keygenRest (parameter : PublicParameter) (seed : MasterSeed) (prf : HashOutput) :
    OracleComp SchemeHashSpec (PublicKey × Seeded.SecretKey) := do
  let sibling ← Seeded.surrogates parameter seed topLayer
  let nodes ← Seeded.treeNodes parameter topLayer Concrete.rootTree seed (keptHeight topLayer) 0
  let root ← Seeded.spineNode parameter topLayer Concrete.rootTree sibling nodes.1
    (layerHeight topLayer - keptHeight topLayer)
  return (⟨root, parameter⟩, ⟨seed, parameter, root, prf, nodes.2, sibling⟩)

/-- Key generation is the key derivation followed by the rest, with `SK.prf` read off the
derivation and stored. -/
theorem keygenFromSeed_eq (seed : MasterSeed) :
    (Seeded.keygenFromSeed seed : OracleComp SchemeHashSpec _) =
      deriveKeys seed >>= fun keys ↦ keygenRest (keyParameter keys) seed (keyPrf keys) :=
  rfl

section keygen

variable (L : SeededHashes)

/-- The rest of key generation stores `SK.prf` and reads nothing else of it. -/
theorem run_keygenRest_updatePrf (parameter : PublicParameter) (seed : MasterSeed)
    (prf prf' : HashOutput) :
    L.run (keygenRest parameter seed prf) =
      ((L.run (keygenRest parameter seed prf')).1,
        updatePrf (L.run (keygenRest parameter seed prf')).2 prf) := by
  simp only [keygenRest, SeededHashes.run_bind, SeededHashes.run_pure]
  rfl

/-- Key generation evaluates to the rest at the table's parameter and `SK.prf`. -/
theorem run_keygenFromSeed_eq_keygenRest :
    L.run (Seeded.keygenFromSeed L.seed : OracleComp SchemeHashSpec _) =
      L.run (keygenRest L.parameter L.seed L.prf) := by
  rw [keygenFromSeed_eq, SeededHashes.run_bind, SeededHashes.run_deriveKeys]
  rfl

end keygen

/-! ## The lazy table against a table -/

section transfer

variable (H : SeededHashes) (p : PrfPublic) (slots : RandomizerSlots)

/-- **The lazy keys.** When the table's parameter is the public parameter and the lazy
implementation answers the queries of the rest of key generation as the table does, the lazy
table's public key is the table's and its secret key is the table's with `SK.prf` zeroed. -/
theorem lazyTable_keys_eq (hparameter : H.parameter = publicParameter (toPublicTable p 0))
    (hqueries : ∀ t ∈ queries H.hashes (keygenRest H.parameter H.seed 0),
      lazyHashes p slots t = H.hashes t) :
    (lazyTable p slots H.seed).publicKey = H.publicKey ∧
      (lazyTable p slots H.seed).secretKey = updatePrf H.secretKey 0 := by
  have hrest : (lazyTable p slots H.seed).run (keygenRest H.parameter H.seed 0) =
      H.run (keygenRest H.parameter H.seed 0) :=
    congrArg Id.run (simulateQ_eq_of_forall_mem_queries _ _ _ hqueries)
  have hlazy : (lazyTable p slots H.seed).run (keygenRest H.parameter H.seed 0) =
      ((lazyTable p slots H.seed).publicKey, (lazyTable p slots H.seed).secretKey) := by
    rw [← SeededHashes.run_keygenFromSeed, run_keygenFromSeed_eq_keygenRest, lazyTable_parameter,
      lazyTable_prf, ← hparameter]
    rfl
  have hhonest : H.run (keygenRest H.parameter H.seed 0) =
      (H.publicKey, updatePrf H.secretKey 0) := by
    have h := H.run_keygenFromSeed
    rw [run_keygenFromSeed_eq_keygenRest, run_keygenRest_updatePrf H _ _ H.prf 0] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [← h1, ← h2]
    change H.run (keygenRest H.parameter H.seed 0) =
      ((H.run (keygenRest H.parameter H.seed 0)).1,
        updatePrf (H.run (keygenRest H.parameter H.seed 0)).2 0)
    exact run_keygenRest_updatePrf H _ _ 0 0
  rw [hrest, hhonest] at hlazy
  exact ⟨(Prod.mk.inj hlazy).1.symm, (Prod.mk.inj hlazy).2.symm⟩

/-- **The lazy signature.** When the table's parameter is the public parameter, the lazy secret
key is the table's with `SK.prf` zeroed, and the lazy implementation answers the queries of the
table's signing of a message as the table does (the randomizer query included: its slot holds the
table's randomizer), the lazy table's signature of the message is the table's. -/
theorem lazyTable_signature_eq (hparameter : H.parameter = publicParameter (toPublicTable p 0))
    (hkey : (lazyTable p slots H.seed).secretKey = updatePrf H.secretKey 0) (message : Message)
    (hqueries : ∀ t ∈ queries H.hashes
      (Seeded.sign H.secretKey message : OracleComp SchemeHashSpec _),
      lazyHashes p slots t = H.hashes t) :
    (lazyTable p slots H.seed).signature message = H.signature message := by
  have hrun : (lazyTable p slots H.seed).run
      (Seeded.sign H.secretKey message : OracleComp SchemeHashSpec _) =
      H.run (Seeded.sign H.secretKey message) :=
    congrArg Id.run (simulateQ_eq_of_forall_mem_queries _ _ _ hqueries)
  have hprf : (lazyTable p slots H.seed).run
      (Seeded.sign (updatePrf H.secretKey 0) message : OracleComp SchemeHashSpec _) =
      (lazyTable p slots H.seed).run (Seeded.sign H.secretKey message) := by
    refine run_sign_updatePrf _ _ _ _ ?_
    rw [SeededHashes.secretKey_parameter, SeededHashes.secretKey_prf, hparameter,
      lazyTable_keccakValue_of_randomizerOf _ _ _ (randomizerOf_randomizerHashInput _ _ _),
      lazyTable_keccakValue_of_randomizerOf _ _ _ (randomizerOf_randomizerHashInput _ _ _)]
  calc (lazyTable p slots H.seed).signature message
      = (lazyTable p slots H.seed).run
          (Seeded.sign (lazyTable p slots H.seed).secretKey message :
            OracleComp SchemeHashSpec _) :=
        (SeededHashes.run_sign _ _).symm
    _ = (lazyTable p slots H.seed).run
          (Seeded.sign (updatePrf H.secretKey 0) message : OracleComp SchemeHashSpec _) := by
        rw [hkey]
    _ = (lazyTable p slots H.seed).run
          (Seeded.sign H.secretKey message : OracleComp SchemeHashSpec _) := hprf
    _ = H.run (Seeded.sign H.secretKey message : OracleComp SchemeHashSpec _) := hrun
    _ = H.signature message := SeededHashes.run_sign _ _

end transfer


end leanSphincs.Quantum

end
