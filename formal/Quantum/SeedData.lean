module

public import Quantum.SeedQueries
public import Quantum.BatchAgreement

@[expose] public section

/-!
# The ideal data at two seeds

Slice S3 of `quantum-security/qrpm-design.md` (§3.4, towards the head cells): the ideal data
(`coinData`) do not look at the seed. The two hashes of the ideal answers at two seeds agree
(`agree_coinSeeded_seed`: the answers are the same function of the queries, and the key
derivation and the secrets are answered alike at any seed), so every value the structure
derives agrees (`SeededHashes.Agree.valueAt`, `batchInputs`, `disclosedLog`, …); with the honest
pools and the honest SHAKE256 calls equal at two seeds (`Quantum/SeedQueries.lean`), the ideal
data at two seeds are equal (`coinData_seed`), and so is the ideal game
(`hardwiredGame_coinData_seed`): the seed is a hidden coordinate the game never reads.

Status: no security theorem is proved here.
-/

open OracleComp OracleSpec

namespace leanSphincs.Quantum

open SufCma

variable [Params]

/-! ## Agreement, continued: the disclosure schedule -/

namespace SeededHashes.Agree

variable {L L' : SeededHashes} (h : L.Agree L')
include h

theorem valueAt (p : ValuePosition) : L.valueAt p = L'.valueAt p := by
  cases p <;> simp only [SeededHashes.valueAt, h.chainValue, h.treeValue, h.spineValue,
    h.surrogate, h.forsSecret, h.forsValue, h.forsKey]

theorem counterSelect (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput) :
    ∀ (attempts counter : ℕ),
      L.counterSelect lay tree leaf message attempts counter =
        L'.counterSelect lay tree leaf message attempts counter
  | 0, _ => rfl
  | attempts + 1, counter => by
    simp only [SeededHashes.counterSelect, h.encoding]
    cases L'.encoding lay tree leaf message (BitVec.ofNat counterBits counter) with
    | some digits => rfl
    | none => exact counterSelect lay tree leaf message attempts (counter + 1)

theorem otsSelect (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput) :
    L.otsSelect lay tree leaf message = L'.otsSelect lay tree leaf message :=
  h.counterSelect lay tree leaf message _ _

theorem layerSelect (index : Index) (lay : Layer) :
    L.layerSelect index lay = L'.layerSelect index lay := by
  rw [SeededHashes.layerSelect, SeededHashes.layerSelect, h.otsSelect, h.layerMessage]

theorem disclosedAt (index : Index) (leaves : FTree → FLeaf) :
    disclosedAt L index leaves = disclosedAt L' index leaves := by
  have hsel : L.layerSelect index = L'.layerSelect index := funext (h.layerSelect index)
  simp only [SufCma.disclosedAt, hsel]

theorem disclosedOf (answer : SigningAnswer) : disclosedOf L answer = disclosedOf L' answer := by
  rcases answer with ⟨sig, _ | digest⟩
  · rfl
  · simp only [SufCma.disclosedOf, h.disclosedAt]

theorem disclosedLog (log : SigningLog Message SigningAnswer) :
    disclosedLog L log = disclosedLog L' log := by
  simp only [SufCma.disclosedLog, h.disclosedOf]

theorem trialsFrom (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput) :
    ∀ (attempts counter : ℕ),
      L.trialsFrom lay tree leaf message attempts counter =
        L'.trialsFrom lay tree leaf message attempts counter
  | 0, _ => rfl
  | attempts + 1, counter => by
    simp only [SeededHashes.trialsFrom, h.encoding,
      trialsFrom lay tree leaf message attempts (counter + 1)]

theorem trialCount (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    L.trialCount lay tree leaf = L'.trialCount lay tree leaf := by
  rw [SeededHashes.trialCount, SeededHashes.trialCount, h.keyMessage, h.trialsFrom]

theorem trialInput (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (counter : ℕ) :
    L.trialInput lay tree leaf counter = L'.trialInput lay tree leaf counter := by
  rw [SeededHashes.trialInput, SeededHashes.trialInput, h.parameter, h.keyMessage]

theorem keyTrials (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    L.keyTrials lay tree leaf = L'.keyTrials lay tree leaf := by
  have hin : L.trialInput lay tree leaf = L'.trialInput lay tree leaf :=
    funext (h.trialInput lay tree leaf)
  rw [SeededHashes.keyTrials, SeededHashes.keyTrials, h.trialCount, hin]

theorem layerTrials (D D' : Set ValuePosition) (lay : Layer) :
    L.layerTrials D D' lay = L'.layerTrials D D' lay := by
  simp only [SeededHashes.layerTrials, h.keyTrials]

theorem batchInputs (D D' : Set ValuePosition) : L.batchInputs D D' = L'.batchInputs D D' := by
  have hv : L.valueAt = L'.valueAt := funext h.valueAt
  have hl : L.layerTrials D D' = L'.layerTrials D D' := funext (h.layerTrials D D')
  simp only [SeededHashes.batchInputs, hl, h.parameter, hv]

theorem batchPortsOf (ports : HashInput → List (ProgramPort RateBits CapacityBits))
    (log : SigningLog Message SigningAnswer) (message : Message) (answer : SigningAnswer) :
    batchPortsOf L ports log message answer = batchPortsOf L' ports log message answer := by
  unfold SufCma.batchPortsOf
  rw [h.batchInputs, h.disclosedLog, h.disclosedLog]

theorem unseeded_secretKey : unseeded L.secretKey = unseeded L'.secretKey := by
  rw [h.secretKey]
  rfl

end SeededHashes.Agree

/-! ## The ideal data at two seeds -/

section coins

variable (coins : Coins) (seed seed' : MasterSeed)

theorem hashes_coinSeeded : (coinSeeded seed coins).hashes = coinHashes coins := rfl

theorem seed_coinSeeded : (coinSeeded seed coins).seed = seed := rfl

/-- **The two hashes of the ideal answers at two seeds agree.** -/
theorem agree_coinSeeded_seed : (coinSeeded seed coins).Agree (coinSeeded seed' coins) := by
  have hkeys : (coinSeeded seed coins).keysOutput = (coinSeeded seed' coins).keysOutput := by
    rw [SeededHashes.keysOutput, SeededHashes.keysOutput, SeededHashes.shakeValue,
      SeededHashes.shakeValue, hashes_coinSeeded, hashes_coinSeeded, seed_coinSeeded,
      seed_coinSeeded, coinHashes_keygenHashInput_seed]
  refine ⟨rfl, hkeys, fun read domain _ ↦ ?_⟩
  rw [SeededHashes.secrets, SeededHashes.secrets, SeededHashes.shakeValue,
    SeededHashes.shakeValue, hashes_coinSeeded, hashes_coinSeeded, seed_coinSeeded,
    seed_coinSeeded, SeededHashes.parameter, SeededHashes.parameter, hkeys,
    coinHashes_keygenHashInput_seed]

/-- The honest values at two seeds are equal. -/
theorem honestValues_coinSeeded_seed :
    honestValues (coinSeeded seed coins) = honestValues (coinSeeded seed' coins) := by
  unfold honestValues
  rw [honestPool_coinSeeded_seed coins seed seed']
  rfl

variable (π : Equiv.Perm SpongeState)

/-- **The ideal data do not look at the seed.** -/
theorem coinData_seed : coinData π seed coins = coinData π seed' coins := by
  have h := agree_coinSeeded_seed coins seed seed'
  have hbatch : (coinData π seed coins).batch = (coinData π seed' coins).batch := by
    funext log message answer
    show batchPortsOf (honestSeeded (coinSeeded seed coins)) (idealPorts π coins) log message
      answer = batchPortsOf (honestSeeded (coinSeeded seed' coins)) (idealPorts π coins) log
        message answer
    rw [SeededHashes.batchPortsOf_honestSeeded, SeededHashes.batchPortsOf_honestSeeded,
      h.batchPortsOf]
  have hpk : (coinData π seed coins).publicKey = (coinData π seed' coins).publicKey :=
    h.publicKey
  have hsk : (coinData π seed coins).secretKey = (coinData π seed' coins).secretKey :=
    h.unseeded_secretKey
  have hpool : (coinData π seed coins).pool = (coinData π seed' coins).pool :=
    honestValues_coinSeeded_seed coins seed seed'
  have hshakes : (coinData π seed coins).shakes = (coinData π seed' coins).shakes :=
    honestShakes_coinSeeded_seed coins seed seed'
  have hinner : (coinData π seed coins).inner = (coinData π seed' coins).inner := rfl
  cases hd : coinData π seed coins
  cases hd' : coinData π seed' coins
  rw [hd] at hpk hsk hpool hshakes hinner hbatch
  rw [hd'] at hpk hsk hpool hshakes hinner hbatch
  simp only at hpk hsk hpool hshakes hinner hbatch
  subst hpk hsk hpool hshakes hinner hbatch
  rfl

/-- **The ideal game is the same program at every seed.** -/
theorem hardwiredGame_coinData_seed (A : SchemeAdversary) :
    hardwiredGame (coinData π seed coins) A = hardwiredGame (coinData π seed' coins) A := by
  rw [coinData_seed coins seed seed' π]

end coins

end leanSphincs.Quantum
