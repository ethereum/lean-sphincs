module

public import Quantum.HardwiredGame

@[expose] public section

/-!
# The signer's one-oracle computation at two seeds

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), adaptive part. The hardwired game's
signer is `signComputation` (`Quantum/HardwiredGame.lean`): the specification's signer with its
SHAKE256 calls answered by the table, a one-oracle computation whose remaining calls are its
Keccak-256 calls. The signer uses the seed in one way only: as the last bytes of the inputs of its
SHAKE256 derivations (`deriveSecrets`, through `otsSecrets`, `surrogates` and `forsSecrets`). This
file shows that **a table whose SHAKE256 answers agree at the derivations of two seeds gives the
same one-oracle computation for the secret key at either seed** (`signAndDigest_seed`): the
later parts make the seed a hidden coordinate of the lazy sampling, and the coin table's answers
at the derivations are the coins of the derivation slots, the same at every seed.

* `tableRun L x`: the computation `x` with its SHAKE256 calls answered by the table `L`
  (`simulateQ (tableShake L)`), with its equations (`tableRun_bind`, `tableRun_deriveSecrets`,
  `tableRun_sequenceFin`, `tableRun_sequenceDep`, …).
* `SeedAgree L parameter seed seed'`: the table's SHAKE256 answers agree at the derivations of
  the two seeds, for every domain and every read.
* The signer's functions at two agreeing seeds, one lemma each, from `tableRun_otsSecrets_seed`
  to `tableRun_sign_seed`; `signAndDigest_seed`: the one-oracle computation of the hardwired
  game's signer is the same at the secret key with either seed.

**Status.** A structural property of the specification's signer; no security theorem is proved
here.
-/

open OracleComp OracleSpec
open leanSphincs.Concrete (sequenceFin sequenceDep sequenceLayers treeIndexAt leafIndexAt)

namespace leanSphincs.Quantum.SufCma

variable [Params]

/-! ## The computation with the SHAKE256 calls answered by the table -/

/-- **The SHAKE256 calls answered by the table**: the one-oracle computation of a two-oracle
computation. -/
noncomputable def tableRun (L : SeededHashes) {α : Type} (x : OracleComp SchemeHashSpec α) :
    OracleComp HashSpec α :=
  simulateQ (tableShake L) x

variable (L : SeededHashes)

theorem tableRun_pure {α : Type} (value : α) :
    tableRun L (pure value : OracleComp SchemeHashSpec α) = pure value :=
  simulateQ_pure _ _

theorem tableRun_bind {α β : Type} (x : OracleComp SchemeHashSpec α)
    (continuation : α → OracleComp SchemeHashSpec β) :
    tableRun L (x >>= continuation) = tableRun L x >>= fun a ↦ tableRun L (continuation a) :=
  simulateQ_bind _ _ _

theorem tableRun_ite {α : Type} (condition : Prop) [Decidable condition]
    (x x' : OracleComp SchemeHashSpec α) :
    tableRun L (if condition then x else x') =
      if condition then tableRun L x else tableRun L x' := by
  split_ifs <;> rfl

theorem tableRun_dite {α : Type} (condition : Prop) [Decidable condition]
    (x : condition → OracleComp SchemeHashSpec α) (x' : ¬ condition → OracleComp SchemeHashSpec α) :
    tableRun L (if h : condition then x h else x' h) =
      if h : condition then tableRun L (x h) else tableRun L (x' h) := by
  split_ifs <;> rfl

/-- A SHAKE256 derivation is answered by the table's `shakeValue`. -/
theorem tableRun_deriveSecrets (read : ShakeRead) (parameter : PublicParameter)
    (domain : KeygenDomain) (seed : MasterSeed) :
    tableRun L (deriveSecrets read parameter domain seed : OracleComp SchemeHashSpec ShakeOutput) =
      pure (L.shakeValue (keygenHashInput parameter domain seed) read) :=
  rfl

theorem tableRun_sequenceFin {α : Type} :
    ∀ {n : ℕ} (computation : Fin n → OracleComp SchemeHashSpec α),
      tableRun L (sequenceFin computation) = sequenceFin fun i ↦ tableRun L (computation i)
  | 0, _ => tableRun_pure L _
  | n + 1, computation => by
    simp only [sequenceFin, tableRun_bind, tableRun_pure,
      tableRun_sequenceFin fun index : Fin n ↦ computation index.succ]

theorem tableRun_sequenceDep :
    ∀ {n : ℕ} {α : Fin n → Type}
      (computation : (i : Fin n) → OracleComp SchemeHashSpec (Option (α i))),
      tableRun L (sequenceDep computation) = sequenceDep fun i ↦ tableRun L (computation i)
  | 0, _, _ => tableRun_pure L _
  | n + 1, α, computation => by
    simp only [sequenceDep, tableRun_bind]
    congr 1
    funext head
    cases head with
    | none => exact tableRun_pure L _
    | some head =>
      simp only [tableRun_bind,
        tableRun_sequenceDep (α := fun i : Fin n ↦ α i.succ) fun i ↦ computation i.succ]
      congr 1
      funext tail
      cases tail <;> exact tableRun_pure L _

theorem tableRun_sequenceLayers {α : Layer → Type}
    (computation : (lay : Layer) → OracleComp SchemeHashSpec (Option (α lay))) :
    tableRun L (sequenceLayers computation) =
      sequenceLayers fun lay ↦ tableRun L (computation lay) :=
  tableRun_sequenceDep L computation

/-! ## Two seeds whose derivations the table answers alike -/

/-- **The table's SHAKE256 answers agree at the derivations of two seeds**: at every domain and
every read. -/
def SeedAgree (parameter : PublicParameter) (seed seed' : MasterSeed) : Prop :=
  ∀ (domain : KeygenDomain) (read : ShakeRead),
    L.shakeValue (keygenHashInput parameter domain seed) read =
      L.shakeValue (keygenHashInput parameter domain seed') read

variable {L} {parameter : PublicParameter} {seed seed' : MasterSeed}
  (h : SeedAgree L parameter seed seed')
include h

theorem tableRun_deriveSecrets_seed (read : ShakeRead) (domain : KeygenDomain) :
    tableRun L (deriveSecrets read parameter domain seed : OracleComp SchemeHashSpec ShakeOutput) =
      tableRun L (deriveSecrets read parameter domain seed') := by
  rw [tableRun_deriveSecrets, tableRun_deriveSecrets, h]

theorem tableRun_otsSecrets_seed (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    tableRun L (Seeded.otsSecrets parameter lay tree leaf seed) =
      tableRun L (Seeded.otsSecrets parameter lay tree leaf seed') := by
  simp only [Seeded.otsSecrets, tableRun_bind, tableRun_deriveSecrets_seed h]

theorem tableRun_oneTimePublicKey_seed (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    tableRun L (Seeded.oneTimePublicKey parameter lay tree leaf seed) =
      tableRun L (Seeded.oneTimePublicKey parameter lay tree leaf seed') := by
  simp only [Seeded.oneTimePublicKey, tableRun_bind, tableRun_otsSecrets_seed h]

theorem tableRun_otsSignFrom_seed (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) : ∀ attempts counter : ℕ,
      tableRun L (Seeded.otsSignFrom parameter lay tree leaf seed message attempts counter) =
        tableRun L (Seeded.otsSignFrom parameter lay tree leaf seed' message attempts counter)
  | 0, _ => rfl
  | attempts + 1, counter => by
    simp only [Seeded.otsSignFrom, tableRun_bind]
    congr 1
    funext encoding
    cases encoding with
    | none => exact tableRun_otsSignFrom_seed lay tree leaf message attempts (counter + 1)
    | some encoding => simp only [tableRun_bind, tableRun_otsSecrets_seed h]

theorem tableRun_otsSign_seed (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) :
    tableRun L (Seeded.otsSign parameter lay tree leaf seed message) =
      tableRun L (Seeded.otsSign parameter lay tree leaf seed' message) :=
  tableRun_otsSignFrom_seed h lay tree leaf message encodingAttemptLimit 0

theorem tableRun_treeNode_seed (lay : Layer) (tree : TreeIndex) : ∀ level nodeIdx : ℕ,
    tableRun L (Seeded.treeNode parameter lay tree seed level nodeIdx) =
      tableRun L (Seeded.treeNode parameter lay tree seed' level nodeIdx)
  | 0, nodeIdx => by
    simp only [Seeded.treeNode, tableRun_bind, tableRun_oneTimePublicKey_seed h]
  | level + 1, nodeIdx => by
    simp only [Seeded.treeNode, tableRun_bind, tableRun_treeNode_seed lay tree level]

theorem tableRun_surrogates_seed (lay : Layer) :
    tableRun L (Seeded.surrogates parameter seed lay) =
      tableRun L (Seeded.surrogates parameter seed' lay) := by
  unfold Seeded.surrogates
  split_ifs
  · simp only [tableRun_bind, tableRun_deriveSecrets_seed h]
  · rfl

theorem tableRun_treeRoot_seed (lay : Layer) (tree : TreeIndex) :
    tableRun L (Seeded.treeRoot parameter lay tree seed) =
      tableRun L (Seeded.treeRoot parameter lay tree seed') := by
  simp only [Seeded.treeRoot, tableRun_bind, tableRun_surrogates_seed h,
    tableRun_treeNode_seed h]

theorem tableRun_treePath_seed (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    tableRun L (Seeded.treePath parameter lay tree seed leaf) =
      tableRun L (Seeded.treePath parameter lay tree seed' leaf) := by
  simp only [Seeded.treePath, tableRun_bind, tableRun_surrogates_seed h, tableRun_sequenceFin,
    tableRun_ite, tableRun_treeNode_seed h]

theorem tableRun_forsSecrets_seed (index : Index) (κ : FTree) :
    tableRun L (Seeded.forsSecrets parameter index κ seed) =
      tableRun L (Seeded.forsSecrets parameter index κ seed') := by
  simp only [Seeded.forsSecrets, tableRun_bind, tableRun_deriveSecrets_seed h]

theorem tableRun_forsRoot_seed (index : Index) (κ : FTree) :
    tableRun L (Seeded.forsRoot parameter index κ seed) =
      tableRun L (Seeded.forsRoot parameter index κ seed') := by
  simp only [Seeded.forsRoot, tableRun_bind, tableRun_forsSecrets_seed h]

theorem tableRun_forsKey_seed (index : Index) :
    tableRun L (Seeded.forsKey parameter index seed) =
      tableRun L (Seeded.forsKey parameter index seed') := by
  simp only [Seeded.forsKey, tableRun_bind, tableRun_sequenceFin, tableRun_forsRoot_seed h]

theorem tableRun_treeOpen_seed (index : Index) (κ : FTree) (leaf : FLeaf) :
    tableRun L (Seeded.treeOpen parameter index κ leaf seed) =
      tableRun L (Seeded.treeOpen parameter index κ leaf seed') := by
  simp only [Seeded.treeOpen, tableRun_bind, tableRun_forsSecrets_seed h]

theorem tableRun_forsOpen_seed (index : Index) (leaves : FTree → FLeaf) :
    tableRun L (Seeded.forsOpen parameter index leaves seed) =
      tableRun L (Seeded.forsOpen parameter index leaves seed') := by
  simp only [Seeded.forsOpen, tableRun_sequenceFin, tableRun_treeOpen_seed h]

theorem tableRun_keyMessage_seed (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    tableRun L (Seeded.keyMessage parameter seed lay tree leaf) =
      tableRun L (Seeded.keyMessage parameter seed' lay tree leaf) := by
  unfold Seeded.keyMessage
  split_ifs
  · simp only [tableRun_bind, tableRun_treeRoot_seed h]
  · simp only [tableRun_bind, tableRun_forsKey_seed h]

variable (root : Digest) (prf : HashOutput) (kept : ℕ → ℕ → Digest) (surrogates : ℕ → Digest)

theorem tableRun_layerPath_seed (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    tableRun L (Seeded.layerPath ⟨seed, parameter, root, prf, kept, surrogates⟩ lay tree leaf) =
      tableRun L
        (Seeded.layerPath ⟨seed', parameter, root, prf, kept, surrogates⟩ lay tree leaf) := by
  unfold Seeded.layerPath
  split_ifs
  · rfl
  · exact tableRun_treePath_seed h lay tree leaf

theorem tableRun_layerMessage_seed (index : Index) (lay : Layer) :
    tableRun L (Seeded.layerMessage ⟨seed, parameter, root, prf, kept, surrogates⟩ index lay) =
      tableRun L (Seeded.layerMessage ⟨seed', parameter, root, prf, kept, surrogates⟩ index lay) :=
  tableRun_keyMessage_seed h lay _ _

theorem tableRun_signLayer_seed (index : Index) (lay : Layer) :
    tableRun L (Seeded.signLayer ⟨seed, parameter, root, prf, kept, surrogates⟩ index lay) =
      tableRun L (Seeded.signLayer ⟨seed', parameter, root, prf, kept, surrogates⟩ index lay) := by
  simp only [Seeded.signLayer, tableRun_bind,
    tableRun_layerMessage_seed h root prf kept surrogates]
  congr 1
  funext message
  simp only [tableRun_otsSign_seed h]
  congr 1
  funext opened
  cases opened with
  | none => rfl
  | some opened =>
    obtain ⟨counter, values⟩ := opened
    simp only [tableRun_bind, tableRun_layerPath_seed h root prf kept surrogates]

omit h in
/-- The walk's attempts do not look at the seed. -/
theorem signDigestLoop_seed (message : Message) : ∀ (attempts : ℕ) (randomness : Randomness),
    (Seeded.signDigestLoop ⟨seed, parameter, root, prf, kept, surrogates⟩ message attempts
        randomness : OracleComp SchemeHashSpec _) =
      Seeded.signDigestLoop ⟨seed', parameter, root, prf, kept, surrogates⟩ message attempts
        randomness
  | 0, _ => rfl
  | attempts + 1, randomness => by
    simp only [Seeded.signDigestLoop]
    congr 1
    funext index
    cases index with
    | none => exact signDigestLoop_seed message attempts (randomness + 1)
    | some index => rfl

theorem tableRun_sign_seed (message : Message) :
    tableRun L (Seeded.sign ⟨seed, parameter, root, prf, kept, surrogates⟩ message) =
      tableRun L (Seeded.sign ⟨seed', parameter, root, prf, kept, surrogates⟩ message) := by
  unfold Seeded.sign
  simp only [tableRun_bind]
  refine congrArg (_ >>= ·) (funext fun base ↦ ?_)
  rw [signDigestLoop_seed]
  refine congrArg (_ >>= ·) (funext fun landed ↦ ?_)
  cases landed with
  | none => rfl
  | some landed =>
    obtain ⟨randomness, index⟩ := landed
    simp only [tableRun_bind, tableRun_forsOpen_seed h, tableRun_sequenceLayers,
      tableRun_signLayer_seed h root prf kept surrogates]

/-- **The hardwired game's signer at two seeds whose derivations the table answers alike** is the
same one-oracle computation. -/
theorem signAndDigest_seed (secretKey : Seeded.SecretKey) (seed' : MasterSeed)
    (h : SeedAgree L secretKey.parameter secretKey.seed seed') (message : Message) :
    simulateQ (tableShake L) (signAndDigest secretKey message) =
      simulateQ (tableShake L) (signAndDigest { secretKey with seed := seed' } message) := by
  obtain ⟨seed, parameter, root, prf, kept, surrogates⟩ := secretKey
  change tableRun L _ = tableRun L _
  simp only [signAndDigest, tableRun_bind, tableRun_sign_seed h root prf kept surrogates]

end leanSphincs.Quantum.SufCma
