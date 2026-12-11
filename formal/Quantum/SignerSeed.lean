module

public import Quantum.HardwiredGame

@[expose] public section

/-!
# The signer's one-oracle computation at two seeds

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), adaptive part. The hardwired game's
signer (`Quantum/HardwiredGame.lean`) runs the specification's signer at the data's secret key
in two phases, the digest phase (`digestPhase`, through the read ports) and the answer phase
(`answerPhase`, `answerValue`), the latter with its calls answered by `honestAnswers`, a split
implementation (`splitImpl`: the Keccak-256 calls by a function to one-oracle computations, the
SHAKE256 calls by a function without a call). The signer uses the seed in one way only: as the
last bytes of the inputs of its SHAKE256 derivations (`deriveSecrets`, through `otsSecrets`,
`surrogates` and `forsSecrets`). This file shows that **a split implementation whose SHAKE256
answers agree at the derivations of two seeds gives the same one-oracle computation for the
secret key at either seed** (`answerPhase_seed`; the digest phase makes no derivation,
`digestPhase_unseeded`), hence that the hardwired game's answer phase at the data of a table,
whose secret key is unseeded, is the answer phase at the table's own key
(`answerValue_tableData`): the later parts make the seed a hidden coordinate of the lazy
sampling, and the signer's program does not depend on it.

* `tableRun keccak shake x`: the computation `x` under the split implementation
  (`simulateQ (splitImpl keccak shake)`), with its equations (`tableRun_bind`,
  `tableRun_deriveSecrets`, `tableRun_sequenceFin`, `tableRun_sequenceDep`, …).
* `SeedAgree shake parameter seed seed'`: the SHAKE256 answers agree at the derivations of the
  two seeds, for every domain and every read.
* The signer's functions at two agreeing seeds, one lemma each, from `tableRun_otsSecrets_seed`
  to `tableRun_sign_seed`; `answerPhase_seed`: the answer phase is the same one-oracle
  computation at the secret key with either seed; `digestPhase_unseeded`: the digest phase does
  not read the seed.
* `exists_keygenHashInput_of_mem_honestCallsOf`: a SHAKE256 query of the honest calls is a
  derivation at the honest seed; `seedAgree_listShake`, the answers off a list keyed by the
  inputs without their seeds agree at any two seeds; `answerValue_tableData`.

**Status.** A structural property of the specification's signer; no security theorem is proved
here.
-/

open OracleComp OracleSpec
open leanSphincs.Concrete (sequenceFin sequenceDep sequenceLayers treeIndexAt leafIndexAt)

namespace leanSphincs.Quantum.SufCma

variable [Params]

/-! ## The computation with the SHAKE256 calls answered by the table -/

/-- **A computation under a split implementation**: the one-oracle computation of a two-oracle
computation. -/
noncomputable def tableRun (keccak : HashInput → OracleComp HashSpec HashOutput)
    (shake : HashInput → ShakeRead → ShakeOutput) {α : Type} (x : OracleComp SchemeHashSpec α) :
    OracleComp HashSpec α :=
  simulateQ (splitImpl keccak shake) x

variable (keccak : HashInput → OracleComp HashSpec HashOutput)
  (shake : HashInput → ShakeRead → ShakeOutput)

theorem tableRun_pure {α : Type} (value : α) :
    tableRun keccak shake (pure value : OracleComp SchemeHashSpec α) = pure value :=
  simulateQ_pure _ _

theorem tableRun_bind {α β : Type} (x : OracleComp SchemeHashSpec α)
    (continuation : α → OracleComp SchemeHashSpec β) :
    tableRun keccak shake (x >>= continuation) =
      tableRun keccak shake x >>= fun a ↦ tableRun keccak shake (continuation a) :=
  simulateQ_bind _ _ _

theorem tableRun_ite {α : Type} (condition : Prop) [Decidable condition]
    (x x' : OracleComp SchemeHashSpec α) :
    tableRun keccak shake (if condition then x else x') =
      if condition then tableRun keccak shake x else tableRun keccak shake x' := by
  split_ifs <;> rfl

theorem tableRun_dite {α : Type} (condition : Prop) [Decidable condition]
    (x : condition → OracleComp SchemeHashSpec α) (x' : ¬ condition → OracleComp SchemeHashSpec α) :
    tableRun keccak shake (if h : condition then x h else x' h) =
      if h : condition then tableRun keccak shake (x h) else tableRun keccak shake (x' h) := by
  split_ifs <;> rfl

/-- A SHAKE256 derivation is answered by `shake`. -/
theorem tableRun_deriveSecrets (read : ShakeRead) (parameter : PublicParameter)
    (domain : KeygenDomain) (seed : MasterSeed) :
    tableRun keccak shake
        (deriveSecrets read parameter domain seed : OracleComp SchemeHashSpec ShakeOutput) =
      pure (shake (keygenHashInput parameter domain seed) read) :=
  rfl

theorem tableRun_sequenceFin {α : Type} :
    ∀ {n : ℕ} (computation : Fin n → OracleComp SchemeHashSpec α),
      tableRun keccak shake (sequenceFin computation) =
        sequenceFin fun i ↦ tableRun keccak shake (computation i)
  | 0, _ => tableRun_pure keccak shake _
  | n + 1, computation => by
    simp only [sequenceFin, tableRun_bind, tableRun_pure,
      tableRun_sequenceFin fun index : Fin n ↦ computation index.succ]

theorem tableRun_sequenceDep :
    ∀ {n : ℕ} {α : Fin n → Type}
      (computation : (i : Fin n) → OracleComp SchemeHashSpec (Option (α i))),
      tableRun keccak shake (sequenceDep computation) =
        sequenceDep fun i ↦ tableRun keccak shake (computation i)
  | 0, _, _ => tableRun_pure keccak shake _
  | n + 1, α, computation => by
    simp only [sequenceDep, tableRun_bind]
    congr 1
    funext head
    cases head with
    | none => exact tableRun_pure keccak shake _
    | some head =>
      simp only [tableRun_bind,
        tableRun_sequenceDep (α := fun i : Fin n ↦ α i.succ) fun i ↦ computation i.succ]
      congr 1
      funext tail
      cases tail <;> exact tableRun_pure keccak shake _

theorem tableRun_sequenceLayers {α : Layer → Type}
    (computation : (lay : Layer) → OracleComp SchemeHashSpec (Option (α lay))) :
    tableRun keccak shake (sequenceLayers computation) =
      sequenceLayers fun lay ↦ tableRun keccak shake (computation lay) :=
  tableRun_sequenceDep keccak shake computation

/-! ## Two seeds whose derivations the table answers alike -/

/-- **The SHAKE256 answers agree at the derivations of two seeds**: at every domain and every
read. -/
def SeedAgree (parameter : PublicParameter) (seed seed' : MasterSeed) : Prop :=
  ∀ (domain : KeygenDomain) (read : ShakeRead),
    shake (keygenHashInput parameter domain seed) read =
      shake (keygenHashInput parameter domain seed') read

variable {keccak} {shake} {parameter : PublicParameter} {seed seed' : MasterSeed}
  (h : SeedAgree shake parameter seed seed')
include h

theorem tableRun_deriveSecrets_seed (read : ShakeRead) (domain : KeygenDomain) :
    tableRun keccak shake
        (deriveSecrets read parameter domain seed : OracleComp SchemeHashSpec ShakeOutput) =
      tableRun keccak shake (deriveSecrets read parameter domain seed') := by
  rw [tableRun_deriveSecrets, tableRun_deriveSecrets, h]

theorem tableRun_otsSecrets_seed (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    tableRun keccak shake (Seeded.otsSecrets parameter lay tree leaf seed) =
      tableRun keccak shake (Seeded.otsSecrets parameter lay tree leaf seed') := by
  simp only [Seeded.otsSecrets, tableRun_bind, tableRun_deriveSecrets_seed h]

theorem tableRun_oneTimePublicKey_seed (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    tableRun keccak shake (Seeded.oneTimePublicKey parameter lay tree leaf seed) =
      tableRun keccak shake (Seeded.oneTimePublicKey parameter lay tree leaf seed') := by
  simp only [Seeded.oneTimePublicKey, tableRun_bind, tableRun_otsSecrets_seed h]

theorem tableRun_otsSignFrom_seed (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) : ∀ attempts counter : ℕ,
      tableRun keccak shake
          (Seeded.otsSignFrom parameter lay tree leaf seed message attempts counter) =
        tableRun keccak shake
          (Seeded.otsSignFrom parameter lay tree leaf seed' message attempts counter)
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
    tableRun keccak shake (Seeded.otsSign parameter lay tree leaf seed message) =
      tableRun keccak shake (Seeded.otsSign parameter lay tree leaf seed' message) :=
  tableRun_otsSignFrom_seed h lay tree leaf message encodingAttemptLimit 0

theorem tableRun_treeNode_seed (lay : Layer) (tree : TreeIndex) : ∀ level nodeIdx : ℕ,
    tableRun keccak shake (Seeded.treeNode parameter lay tree seed level nodeIdx) =
      tableRun keccak shake (Seeded.treeNode parameter lay tree seed' level nodeIdx)
  | 0, nodeIdx => by
    simp only [Seeded.treeNode, tableRun_bind, tableRun_oneTimePublicKey_seed h]
  | level + 1, nodeIdx => by
    simp only [Seeded.treeNode, tableRun_bind, tableRun_treeNode_seed lay tree level]

theorem tableRun_surrogates_seed (lay : Layer) :
    tableRun keccak shake (Seeded.surrogates parameter seed lay) =
      tableRun keccak shake (Seeded.surrogates parameter seed' lay) := by
  unfold Seeded.surrogates
  split_ifs
  · simp only [tableRun_bind, tableRun_deriveSecrets_seed h]
  · rfl

theorem tableRun_treeRoot_seed (lay : Layer) (tree : TreeIndex) :
    tableRun keccak shake (Seeded.treeRoot parameter lay tree seed) =
      tableRun keccak shake (Seeded.treeRoot parameter lay tree seed') := by
  simp only [Seeded.treeRoot, tableRun_bind, tableRun_surrogates_seed h,
    tableRun_treeNode_seed h]

theorem tableRun_treePath_seed (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    tableRun keccak shake (Seeded.treePath parameter lay tree seed leaf) =
      tableRun keccak shake (Seeded.treePath parameter lay tree seed' leaf) := by
  simp only [Seeded.treePath, tableRun_bind, tableRun_surrogates_seed h, tableRun_sequenceFin,
    tableRun_ite, tableRun_treeNode_seed h]

theorem tableRun_forsSecrets_seed (index : Index) (κ : FTree) :
    tableRun keccak shake (Seeded.forsSecrets parameter index κ seed) =
      tableRun keccak shake (Seeded.forsSecrets parameter index κ seed') := by
  simp only [Seeded.forsSecrets, tableRun_bind, tableRun_deriveSecrets_seed h]

theorem tableRun_forsRoot_seed (index : Index) (κ : FTree) :
    tableRun keccak shake (Seeded.forsRoot parameter index κ seed) =
      tableRun keccak shake (Seeded.forsRoot parameter index κ seed') := by
  simp only [Seeded.forsRoot, tableRun_bind, tableRun_forsSecrets_seed h]

theorem tableRun_forsKey_seed (index : Index) :
    tableRun keccak shake (Seeded.forsKey parameter index seed) =
      tableRun keccak shake (Seeded.forsKey parameter index seed') := by
  simp only [Seeded.forsKey, tableRun_bind, tableRun_sequenceFin, tableRun_forsRoot_seed h]

theorem tableRun_treeOpen_seed (index : Index) (κ : FTree) (leaf : FLeaf) :
    tableRun keccak shake (Seeded.treeOpen parameter index κ leaf seed) =
      tableRun keccak shake (Seeded.treeOpen parameter index κ leaf seed') := by
  simp only [Seeded.treeOpen, tableRun_bind, tableRun_forsSecrets_seed h]

theorem tableRun_forsOpen_seed (index : Index) (leaves : FTree → FLeaf) :
    tableRun keccak shake (Seeded.forsOpen parameter index leaves seed) =
      tableRun keccak shake (Seeded.forsOpen parameter index leaves seed') := by
  simp only [Seeded.forsOpen, tableRun_sequenceFin, tableRun_treeOpen_seed h]

theorem tableRun_keyMessage_seed (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    tableRun keccak shake (Seeded.keyMessage parameter seed lay tree leaf) =
      tableRun keccak shake (Seeded.keyMessage parameter seed' lay tree leaf) := by
  unfold Seeded.keyMessage
  split_ifs
  · simp only [tableRun_bind, tableRun_treeRoot_seed h]
  · simp only [tableRun_bind, tableRun_forsKey_seed h]

variable (root : Digest) (prf : HashOutput) (kept : ℕ → ℕ → Digest) (surrogates : ℕ → Digest)

theorem tableRun_layerPath_seed (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    tableRun keccak shake
        (Seeded.layerPath ⟨seed, parameter, root, prf, kept, surrogates⟩ lay tree leaf) =
      tableRun keccak shake
        (Seeded.layerPath ⟨seed', parameter, root, prf, kept, surrogates⟩ lay tree leaf) := by
  unfold Seeded.layerPath
  split_ifs
  · rfl
  · exact tableRun_treePath_seed h lay tree leaf

theorem tableRun_layerMessage_seed (index : Index) (lay : Layer) :
    tableRun keccak shake
        (Seeded.layerMessage ⟨seed, parameter, root, prf, kept, surrogates⟩ index lay) =
      tableRun keccak shake
        (Seeded.layerMessage ⟨seed', parameter, root, prf, kept, surrogates⟩ index lay) :=
  tableRun_keyMessage_seed h lay _ _

theorem tableRun_signLayer_seed (index : Index) (lay : Layer) :
    tableRun keccak shake
        (Seeded.signLayer ⟨seed, parameter, root, prf, kept, surrogates⟩ index lay) =
      tableRun keccak shake
        (Seeded.signLayer ⟨seed', parameter, root, prf, kept, surrogates⟩ index lay) := by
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
    tableRun keccak shake (Seeded.sign ⟨seed, parameter, root, prf, kept, surrogates⟩ message) =
      tableRun keccak shake
        (Seeded.sign ⟨seed', parameter, root, prf, kept, surrogates⟩ message) := by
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

omit h in
/-- **The signer's answer phase at two seeds whose derivations the implementation answers
alike** is the same one-oracle computation. -/
theorem answerPhase_seed (secretKey : Seeded.SecretKey) (seed' : MasterSeed)
    (h : SeedAgree shake secretKey.parameter secretKey.seed seed')
    (digest : Randomness × MessageDigest) :
    simulateQ (splitImpl keccak shake) (answerPhase secretKey digest) =
      simulateQ (splitImpl keccak shake)
        (answerPhase { secretKey with seed := seed' } digest) := by
  obtain ⟨seed, parameter, root, prf, kept, surrogates⟩ := secretKey
  change tableRun keccak shake _ = tableRun keccak shake _
  simp only [answerPhase, tableRun_bind, tableRun_forsOpen_seed h, tableRun_sequenceLayers,
    tableRun_signLayer_seed h root prf kept surrogates]

omit h in
/-- **The digest phase does not read the seed.** -/
theorem digestPhase_unseeded (secretKey : Seeded.SecretKey) (message : Message) :
    digestPhase (unseeded secretKey) message = digestPhase secretKey message := by
  obtain ⟨seed, parameter, root, prf, kept, surrogates⟩ := secretKey
  simp only [digestPhase, unseeded,
    signDigestLoop_seed (seed := 0) (seed' := seed) root prf kept surrogates message]

/-! ## The hardwired game's signer -/

omit h in
/-- A SHAKE256 query of the honest calls is a derivation at the honest seed. -/
theorem exists_keygenHashInput_of_mem_honestCallsOf (L : SeededHashes)
    {call : HashInput × ShakeRead} (h : .inr call ∈ queries L.hashes (honestCallsOf L.seed)) :
    ∃ (parameter : PublicParameter) (domain : KeygenDomain),
      call.1 = keygenHashInput parameter domain L.seed := by
  by_cases hkeys : (.inr call : SchemeHashSpec.Domain) =
    .inr (keygenHashInput keyTag .keys L.seed, .keys)
  · rw [Sum.inr.inj hkeys]
    exact ⟨keyTag, .keys, rfl⟩
  · obtain ⟨domain, -, -, -, hinput⟩ :=
      (L.shaped_honestCallsOf_of_ne (m := ∅) h hkeys).derivation_cases
    exact ⟨L.parameter, domain, hinput⟩

omit h in
/-- **The list of the honest SHAKE256 calls answers an honest call by the table's value**: the
first entry at the call's key is a derivation at the honest seed of the same domain, the call
itself. -/
theorem listShake_honestShakes (L : HonestTable) {call : HashInput × ShakeRead}
    (h : .inr call ∈ queries L.hashes (honestCallsOf L.seed)) :
    listShake (honestShakes L) call.1 call.2 = L.shakeValue call.1 call.2 := by
  unfold listShake
  rcases hfind : (honestShakes L).find? (fun entry ↦ entry.1 = (unseed call.1, call.2))
    with _ | entry
  · exact absurd (List.find?_eq_none.1 hfind ((unseed call.1, call.2), L.shakeValue call.1 call.2)
      (List.mem_map.2 ⟨call, List.mem_filterMap.2 ⟨.inr call, h, rfl⟩, rfl⟩)) (by simp)
  · obtain ⟨call', hcall', hentry⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hfind)
    have hkey := List.find?_some hfind
    simp only [decide_eq_true_eq] at hkey
    rw [hfind]
    dsimp only
    rw [← hentry] at hkey ⊢
    dsimp only at hkey ⊢
    obtain ⟨hfst, hsnd⟩ := Prod.mk.inj hkey
    have hc' : .inr call' ∈ queries L.hashes (honestCallsOf L.seed) := by
      obtain ⟨t, ht, hct⟩ := List.mem_filterMap.1 hcall'
      cases t with
      | inl _ => exact absurd hct (by simp [shakeCallOf])
      | inr c =>
        cases Option.some.inj hct
        exact ht
    obtain ⟨parameter, domain, hinput⟩ :=
      exists_keygenHashInput_of_mem_honestCallsOf L.toSeededHashes h
    obtain ⟨parameter', domain', hinput'⟩ :=
      exists_keygenHashInput_of_mem_honestCallsOf L.toSeededHashes hc'
    have hreseed : reseed L.seed call.1 = call.1 := by
      rw [hinput]
      exact reseed_keygenHashInput _ _ _ _
    have hreseed' : reseed L.seed call'.1 = call'.1 := by
      rw [hinput']
      exact reseed_keygenHashInput _ _ _ _
    have hfirst : call'.1 = call.1 :=
      calc call'.1 = reseed L.seed call'.1 := hreseed'.symm
        _ = reseed L.seed call.1 := by rw [reseed, reseed, hfst]
        _ = call.1 := hreseed
    rw [hfirst, hsnd]

omit h in
/-- The answers off a list, keyed by the inputs without their seeds, agree at the derivations
of any two seeds. -/
theorem seedAgree_listShake (shakes : List ((HashInput × ShakeRead) × ShakeOutput))
    (parameter : PublicParameter) (seed seed' : MasterSeed) :
    SeedAgree (listShake shakes) parameter seed seed' :=
  fun _ _ ↦ by simp only [listShake, unseed_keygenHashInput]

omit h in
/-- **The hardwired game's answer at the data of a table is the answer phase at the table's own
key**, with the data's honest answers. -/
theorem answerValue_tableData (θ : DecomposedTable) (digest : Randomness × MessageDigest) :
    answerValue (tableData θ) digest =
      evalWithAnswerFn (fun _ ↦ pure (0 : HashOutput)) (simulateQ (honestAnswers (tableData θ))
        (answerPhase (decomposedTable θ).secretKey digest)) :=
  congrArg (evalWithAnswerFn _)
    (answerPhase_seed (unseeded (decomposedTable θ).secretKey) (decomposedTable θ).secretKey.seed
      (seedAgree_listShake _ _ _ _) digest)

end leanSphincs.Quantum.SufCma
