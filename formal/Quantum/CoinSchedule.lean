module

public import Quantum.CoinLabel
public import Quantum.SignerSeed

@[expose] public section

/-!
# The disclosure schedule under the ideal answers

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), adaptive part. The ideal game reads the
signer's answers and the disclosure schedule off the coins of the honest cells
(`coinData`, `Quantum/CoinTable.lean`). This file proves what both depend on: the trial coins
of the keys the signer uses, and the coins of the positions the answer discloses.

* **The trial coins** (`trialCoin`, `trialCoins`, `pathCoins`): the output coin of a key's
  encoding at a counter, the coins at the counters a key's search tries, and those of the keys
  on the path of an index. Under the ideal answers an encoding is read off its trial coin
  whatever the message (`encoding_coinSeeded_eq_of_agree`), so that the counter search, the
  trial count and the selection of a key agree on its trial coins
  (`trialsFrom_coinSeeded_eq_of_agree`, `counterSelect_coinSeeded_eq_of_agree`,
  `trialCount_coinSeeded_eq_of_agreeOn`, `layerSelect_coinSeeded_eq_of_agreeOn`), and the
  positions a landing discloses agree on the path's coins
  (`disclosedAt_coinSeeded_eq_of_agreeOn`).
* **The answer phase** (`answerSignature`): the signer's answer at a landing, the FORS opening
  and every layer's signature, as the run of the answer phase at any two hashes
  (`run_answerPhase`). Under the ideal answers it agrees on the path's trial coins and the coins
  of the positions the landing discloses (`answerSignature_coinSeeded_eq_of_agreeOn`), and the
  ideal data's answer is it (`answerValue_coinData_eq`, `signAnswerOf_coinData`): every call of
  the answer phase at a landed index is an honest call, answered off the honest values.
* **Covered inputs** (`InputsCovered`): the label of the head block of every public input at
  the disclosed positions is disclosed. Then the trial coins of a key whose message position is
  disclosed agree (`agreeOn_trialCoins_of_covered`), the path's coins of an index whose key
  messages are disclosed agree (`agreeOn_pathCoins_of_covered`), and the positions a transcript
  discloses are the same under the two coins (`disclosedLog_coinSeeded_eq_of_covered`): the
  schedule of the next batch is a function of the disclosed coins.

**Status.** Deterministic bookkeeping about the ideal data; the agreement of the game's runs and
the lazy sampling of the coins are later parts, and no security theorem is proved here.
-/

open OracleComp OracleSpec Finset
open leanSphincs.Concrete (treeIndexAt leafIndexAt digestIndex digestLeaves)

namespace leanSphincs.Quantum

open SufCma

variable [Params]

/-! ## The trial coins -/

/-- **The trial coin of a key at a counter**: the output coin of its encoding at the counter's
occurrence. -/
def trialCoin (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (counter : ℕ) : CoinName :=
  outputCoin (.encoding lay tree leaf) (counterOccurrence (BitVec.ofNat counterBits counter))

/-- **The trial coins of a key**: at the counters its search tries. -/
def trialCoins (L : SeededHashes) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    Finset CoinName :=
  (Finset.range (L.trialCount lay tree leaf)).image (trialCoin lay tree leaf)

theorem trialCoin_mem_trialCoins (L : SeededHashes) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) {counter : ℕ} (hc : counter < L.trialCount lay tree leaf) :
    trialCoin lay tree leaf counter ∈ trialCoins L lay tree leaf :=
  Finset.mem_image_of_mem _ (Finset.mem_range.2 hc)

/-- **The trial coins of the keys on the path of an index.** -/
def pathCoins (L : SeededHashes) (index : Index) : Finset CoinName :=
  univ.biUnion fun lay ↦ trialCoins L lay (treeIndexAt index lay) (leafIndexAt index lay)

theorem trialCoins_subset_pathCoins (L : SeededHashes) (index : Index) (lay : Layer) :
    trialCoins L lay (treeIndexAt index lay) (leafIndexAt index lay) ⊆ pathCoins L index :=
  Finset.subset_biUnion_of_mem
    (fun lay ↦ trialCoins L lay (treeIndexAt index lay) (leafIndexAt index lay)) (mem_univ lay)

section selections

variable (seed : MasterSeed) {coins coins' : Coins}

/-- **An encoding under the ideal answers is read off its trial coin, whatever the message.** -/
theorem encoding_coinSeeded_eq_of_agree (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    {message message' : HashInput} (hmessage : message.length = hashBytes)
    (hmessage' : message'.length = hashBytes) {counter : ℕ}
    (h : coins (trialCoin lay tree leaf counter) = coins' (trialCoin lay tree leaf counter)) :
    (coinSeeded seed coins).encoding lay tree leaf message (BitVec.ofNat counterBits counter) =
      (coinSeeded seed coins').encoding lay tree leaf message'
        (BitVec.ofNat counterBits counter) := by
  rw [SeededHashes.encoding_coinSeeded seed coins lay tree leaf hmessage,
    SeededHashes.encoding_coinSeeded seed coins' lay tree leaf hmessage']
  unfold trialCoin at h
  rw [h]

/-- The trial counts agree on the encodings at the counters tried. -/
theorem trialsFrom_coinSeeded_eq_of_agree (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    {message message' : HashInput} (hmessage : message.length = hashBytes)
    (hmessage' : message'.length = hashBytes) :
    ∀ attempts counter : ℕ,
      (∀ k < (coinSeeded seed coins).trialsFrom lay tree leaf message attempts counter,
        (coinSeeded seed coins).encoding lay tree leaf message
            (BitVec.ofNat counterBits (counter + k)) =
          (coinSeeded seed coins').encoding lay tree leaf message'
            (BitVec.ofNat counterBits (counter + k))) →
      (coinSeeded seed coins).trialsFrom lay tree leaf message attempts counter =
        (coinSeeded seed coins').trialsFrom lay tree leaf message' attempts counter
  | 0, _, _ => by simp only [SeededHashes.trialsFrom]
  | attempts + 1, counter, h => by
    have he := h 0 (by simp only [SeededHashes.trialsFrom]; split_ifs <;> omega)
    rw [Nat.add_zero] at he
    simp only [SeededHashes.trialsFrom, he]
    split_ifs with hsome
    · rfl
    · rw [trialsFrom_coinSeeded_eq_of_agree lay tree leaf hmessage hmessage' attempts (counter + 1)
        fun k hk ↦ by
          have := h (k + 1) (by
            simp only [SeededHashes.trialsFrom, he, hsome, Bool.false_eq_true, ite_false]
            omega)
          rwa [Nat.add_comm k 1, ← Nat.add_assoc] at this]

/-- The counter searches agree on the encodings at the counters tried. -/
theorem counterSelect_coinSeeded_eq_of_agree (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    {message message' : HashInput} (hmessage : message.length = hashBytes)
    (hmessage' : message'.length = hashBytes) :
    ∀ attempts counter : ℕ,
      (∀ k < (coinSeeded seed coins).trialsFrom lay tree leaf message attempts counter,
        (coinSeeded seed coins).encoding lay tree leaf message
            (BitVec.ofNat counterBits (counter + k)) =
          (coinSeeded seed coins').encoding lay tree leaf message'
            (BitVec.ofNat counterBits (counter + k))) →
      (coinSeeded seed coins).counterSelect lay tree leaf message attempts counter =
        (coinSeeded seed coins').counterSelect lay tree leaf message' attempts counter
  | 0, _, _ => by simp only [SeededHashes.counterSelect]
  | attempts + 1, counter, h => by
    have he := h 0 (by simp only [SeededHashes.trialsFrom]; split_ifs <;> omega)
    rw [Nat.add_zero] at he
    simp only [SeededHashes.counterSelect, he]
    cases hsome : (coinSeeded seed coins').encoding lay tree leaf message'
        (BitVec.ofNat counterBits counter) with
    | some digits => rfl
    | none =>
      exact counterSelect_coinSeeded_eq_of_agree lay tree leaf hmessage hmessage' attempts
        (counter + 1) fun k hk ↦ by
          have := h (k + 1) (by
            simp only [SeededHashes.trialsFrom, he, hsome, Option.isSome_none, Bool.false_eq_true,
              ite_false]
            omega)
          rwa [Nat.add_comm k 1, ← Nat.add_assoc] at this

/-- **A key's trial count agrees on its trial coins.** -/
theorem trialCount_coinSeeded_eq_of_agreeOn (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (h : AgreeOn (trialCoins (coinSeeded seed coins) lay tree leaf) coins coins') :
    (coinSeeded seed coins).trialCount lay tree leaf =
      (coinSeeded seed coins').trialCount lay tree leaf := by
  unfold SeededHashes.trialCount
  exact trialsFrom_coinSeeded_eq_of_agree seed lay tree leaf
    (SeededHashes.length_keyMessage _ lay tree leaf)
    (SeededHashes.length_keyMessage _ lay tree leaf)
    encodingAttemptLimit 0 fun k hk ↦ by
      rw [Nat.zero_add]
      exact encoding_coinSeeded_eq_of_agree seed lay tree leaf
        (SeededHashes.length_keyMessage _ lay tree leaf)
        (SeededHashes.length_keyMessage _ lay tree leaf)
        (h _ (trialCoin_mem_trialCoins _ lay tree leaf hk))

/-- **A key's selection agrees on its trial coins.** -/
theorem otsSelect_coinSeeded_eq_of_agreeOn (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (h : AgreeOn (trialCoins (coinSeeded seed coins) lay tree leaf) coins coins') :
    (coinSeeded seed coins).otsSelect lay tree leaf
        ((coinSeeded seed coins).keyMessage lay tree leaf) =
      (coinSeeded seed coins').otsSelect lay tree leaf
        ((coinSeeded seed coins').keyMessage lay tree leaf) := by
  unfold SeededHashes.otsSelect
  exact counterSelect_coinSeeded_eq_of_agree seed lay tree leaf
    (SeededHashes.length_keyMessage _ lay tree leaf)
    (SeededHashes.length_keyMessage _ lay tree leaf)
    encodingAttemptLimit 0 fun k hk ↦ by
      rw [Nat.zero_add]
      exact encoding_coinSeeded_eq_of_agree seed lay tree leaf
        (SeededHashes.length_keyMessage _ lay tree leaf)
        (SeededHashes.length_keyMessage _ lay tree leaf)
        (h _ (trialCoin_mem_trialCoins _ lay tree leaf hk))

theorem layerSelect_coinSeeded_eq_of_agreeOn (index : Index) (lay : Layer)
    (h : AgreeOn (trialCoins (coinSeeded seed coins) lay (treeIndexAt index lay)
      (leafIndexAt index lay)) coins coins') :
    (coinSeeded seed coins).layerSelect index lay =
      (coinSeeded seed coins').layerSelect index lay := by
  unfold SeededHashes.layerSelect SeededHashes.layerMessage
  exact otsSelect_coinSeeded_eq_of_agreeOn seed lay _ _ h

/-- **The positions a landing discloses agree on the path's trial coins.** -/
theorem disclosedAt_coinSeeded_eq_of_agreeOn (index : Index) (leaves : FTree → FLeaf)
    (h : AgreeOn (pathCoins (coinSeeded seed coins) index) coins coins') :
    disclosedAt (coinSeeded seed coins) index leaves =
      disclosedAt (coinSeeded seed coins') index leaves := by
  have hselect : ∀ lay, (coinSeeded seed coins).layerSelect index lay =
      (coinSeeded seed coins').layerSelect index lay :=
    fun lay ↦ layerSelect_coinSeeded_eq_of_agreeOn seed index lay
      (h.mono (trialCoins_subset_pathCoins _ index lay))
  unfold disclosedAt
  simp only [hselect]

end selections

/-! ## The answer phase -/

namespace SeededHashes

variable (L : SeededHashes)

/-- **The signer's answer at a landing**: the FORS opening at the leaves and the signature of
every layer on the path of the index, none when a layer has no signature. -/
def answerSignature (randomness : Randomness) (index : Index) (leaves : FTree → FLeaf) :
    Option Signature :=
  if hlayers : ∀ lay, (L.layerSignature index lay).isSome then
    some ⟨randomness, L.forsOpening index leaves,
      fun lay ↦ (L.layerSignature index lay).get (hlayers lay)⟩
  else none

/-- **The answer phase at a digest runs to the answer at its landing.** -/
theorem run_answerPhase (digest : Randomness × MessageDigest) :
    L.run (answerPhase L.secretKey digest) =
      L.answerSignature digest.1 (digestIndex digest.2) (digestLeaves digest.2) := by
  simp only [answerPhase, answerSignature, run_bind, secretKey_parameter, secretKey_seed,
    run_forsOpen, run_sequenceLayers, run_signLayer]
  by_cases hlayers : ∀ lay, (L.layerSignature (digestIndex digest.2) lay).isSome
  · simp only [dite_eq_left hlayers]
    rfl
  · simp only [dite_eq_right hlayers]
    rfl

theorem layerSignature_isSome_iff (index : Index) (lay : Layer) :
    (L.layerSignature index lay).isSome ↔ (L.layerSelect index lay).isSome := by
  rw [layerSignature_eq, Option.isSome_map]

/-- A position of a FORS opening is disclosed at a landing whose layers are all selected. -/
theorem mem_disclosedAt_of_mem_forsDisclosed {index : Index}
    (hlayers : ∀ lay, (L.layerSelect index lay).isSome) {leaves : FTree → FLeaf}
    {p : ValuePosition} (hp : p ∈ forsDisclosed index leaves) :
    p ∈ disclosedAt L index leaves := by
  unfold disclosedAt
  rw [dite_eq_left hlayers]
  exact Or.inl hp

/-- A position of a layer's signature is disclosed at a landing whose layers are all selected. -/
theorem mem_disclosedAt_of_mem_layerDisclosed {index : Index}
    (hlayers : ∀ lay, (L.layerSelect index lay).isSome) (leaves : FTree → FLeaf) (lay : Layer)
    {selected : Counter × Encoding} (hselect : L.layerSelect index lay = some selected)
    {p : ValuePosition}
    (hp : p ∈ layerDisclosed lay (treeIndexAt index lay) (leafIndexAt index lay) selected.2) :
    p ∈ disclosedAt L index leaves := by
  unfold disclosedAt
  rw [dite_eq_left hlayers]
  refine Or.inr (Set.mem_iUnion.2 ⟨lay, ?_⟩)
  simp only [hselect, Option.get_some]
  exact hp

end SeededHashes

theorem positionCoins_chainPosition (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chain : ChainIndex) {step : ℕ} (hstep : step < chainLength) :
    positionCoins (chainPosition lay tree leaf chain step) =
      chainCoins lay tree leaf chain step := by
  simp only [chainPosition, positionCoins, Nat.mod_eq_of_lt hstep]

/-- Two FORS openings with the same secret and path are equal. -/
theorem treeOpening_ext {opening opening' : TreeOpening}
    (hsecret : opening.secret = opening'.secret) (hpath : ∀ z, opening.path z = opening'.path z) :
    opening = opening' := by
  obtain ⟨secret, path⟩ := opening
  obtain ⟨secret', path'⟩ := opening'
  dsimp only at hsecret hpath
  rw [hsecret, funext hpath]

section answer

variable (seed : MasterSeed) {coins coins' : Coins}

/-- **A layer's signature at a landed index agrees** on the trial coins of its key and the coins
of the positions the landing discloses. -/
theorem layerSignature_coinSeeded_eq_of_agreeOn {index : Index} (hland : Landed index)
    (leaves : FTree → FLeaf) (lay : Layer)
    (hlayers : ∀ lay, ((coinSeeded seed coins).layerSelect index lay).isSome)
    (hselect : AgreeOn (trialCoins (coinSeeded seed coins) lay (treeIndexAt index lay)
      (leafIndexAt index lay)) coins coins')
    (hvalues : ∀ p ∈ disclosedAt (coinSeeded seed coins) index leaves,
      AgreeOn (positionCoins p) coins coins') :
    (coinSeeded seed coins).layerSignature index lay =
      (coinSeeded seed coins').layerSignature index lay := by
  rw [SeededHashes.layerSignature_eq, SeededHashes.layerSignature_eq,
    ← layerSelect_coinSeeded_eq_of_agreeOn seed index lay hselect]
  obtain ⟨selected, hsel⟩ := Option.isSome_iff_exists.1 (hlayers lay)
  rw [hsel]
  have hdisc : ∀ p ∈ layerDisclosed lay (treeIndexAt index lay) (leafIndexAt index lay)
      selected.2, AgreeOn (positionCoins p) coins coins' :=
    fun p hp ↦ hvalues p
      (SeededHashes.mem_disclosedAt_of_mem_layerDisclosed _ hlayers leaves lay hsel hp)
  rw [Option.map_some, Option.map_some]
  refine congrArg some ?_
  rw [LayerSignature.mk.injEq]
  refine ⟨rfl, ?_, ?_⟩
  · funext chain
    refine chainValue_coinSeeded_eq_of_agreeOn seed lay _ _ chain _ ?_
    rw [← positionCoins_chainPosition lay _ _ chain (selected.2 chain).isLt]
    exact hdisc _ (Or.inl ⟨chain, rfl⟩)
  · rw [SeededHashes.layerPath_of_landed _ hland lay, SeededHashes.layerPath_of_landed _ hland lay]
    funext z
    rw [SeededHashes.treePath_eq_valueAt, SeededHashes.treePath_eq_valueAt]
    exact valueAt_coinSeeded_eq_of_agreeOn seed _ (hdisc _ (Or.inr ⟨z, rfl⟩))

/-- **The FORS opening at a landing agrees** on the coins of the positions it discloses. -/
theorem forsOpening_coinSeeded_eq_of_agreeOn (index : Index) (leaves : FTree → FLeaf)
    (hvalues : ∀ p ∈ forsDisclosed index leaves, AgreeOn (positionCoins p) coins coins') :
    (coinSeeded seed coins).forsOpening index leaves =
      (coinSeeded seed coins').forsOpening index leaves := by
  funext κ
  have hpath : ∀ z, ((coinSeeded seed coins).treeOpening index κ (leaves κ)).path z =
      ((coinSeeded seed coins').treeOpening index κ (leaves κ)).path z := fun z ↦ by
    rw [SeededHashes.treeOpening_path_eq_valueAt, SeededHashes.treeOpening_path_eq_valueAt]
    exact valueAt_coinSeeded_eq_of_agreeOn seed _ (hvalues _ ⟨κ, Or.inr ⟨z, rfl⟩⟩)
  have hsecret : (coinSeeded seed coins).forsSecret index κ (leaves κ) =
      (coinSeeded seed coins').forsSecret index κ (leaves κ) :=
    valueAt_coinSeeded_eq_of_agreeOn seed (.forsSecret index κ (leaves κ))
      (hvalues _ ⟨κ, Or.inl rfl⟩)
  exact treeOpening_ext hsecret hpath

/-- **The answer at a landed index agrees** on the path's trial coins and the coins of the
positions the landing discloses. -/
theorem answerSignature_coinSeeded_eq_of_agreeOn (randomness : Randomness) {index : Index}
    (hland : Landed index) (leaves : FTree → FLeaf)
    (hselect : AgreeOn (pathCoins (coinSeeded seed coins) index) coins coins')
    (hvalues : ∀ p ∈ disclosedAt (coinSeeded seed coins) index leaves,
      AgreeOn (positionCoins p) coins coins') :
    (coinSeeded seed coins).answerSignature randomness index leaves =
      (coinSeeded seed coins').answerSignature randomness index leaves := by
  have hlayers' : ∀ lay, (coinSeeded seed coins).layerSelect index lay =
      (coinSeeded seed coins').layerSelect index lay :=
    fun lay ↦ layerSelect_coinSeeded_eq_of_agreeOn seed index lay
      (hselect.mono (trialCoins_subset_pathCoins _ index lay))
  by_cases hlayers : ∀ lay, ((coinSeeded seed coins).layerSelect index lay).isSome
  · have hsig : ∀ lay, (coinSeeded seed coins).layerSignature index lay =
        (coinSeeded seed coins').layerSignature index lay :=
      fun lay ↦ layerSignature_coinSeeded_eq_of_agreeOn seed hland leaves lay hlayers
        (hselect.mono (trialCoins_subset_pathCoins _ index lay)) hvalues
    have hfors := forsOpening_coinSeeded_eq_of_agreeOn seed index leaves fun p hp ↦
      hvalues p (SeededHashes.mem_disclosedAt_of_mem_forsDisclosed _ hlayers hp)
    unfold SeededHashes.answerSignature
    simp only [hsig, hfors]
  · have hnone : ¬ ∀ lay, ((coinSeeded seed coins).layerSignature index lay).isSome :=
      fun h ↦ hlayers fun lay ↦ (SeededHashes.layerSignature_isSome_iff _ index lay).1 (h lay)
    have hnone' : ¬ ∀ lay, ((coinSeeded seed coins').layerSignature index lay).isSome :=
      fun h ↦ hlayers fun lay ↦ by
        rw [hlayers' lay]
        exact (SeededHashes.layerSignature_isSome_iff _ index lay).1 (h lay)
    unfold SeededHashes.answerSignature
    rw [dite_eq_right hnone, dite_eq_right hnone']

end answer

/-! ## The ideal data's answer -/

namespace SeededHashes

variable (L : SeededHashes)

/-- A query of the signer's calls at the honest key is an honest query. -/
theorem mem_queries_honestCallsOf_of_signerCalls {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries L.hashes (signerCalls L.secretKey)) :
    t ∈ queries L.hashes (honestCallsOf L.seed) := by
  unfold honestCallsOf
  rw [queries_bind]
  refine List.mem_append_right _ ?_
  have h : (simulateQ L.hashes (Seeded.keygenFromSeed L.seed : OracleComp SchemeHashSpec _)).run =
      (L.publicKey, L.secretKey) := L.run_keygenFromSeed
  rw [h]
  exact ht

/-- **A query of the answer phase at the honest key is an honest query**, at a landed index: the
FORS opening and the layers are among the index's calls. -/
theorem mem_queries_honestCallsOf_of_answerPhase (digest : Randomness × MessageDigest)
    (hland : Landed (digestIndex digest.2)) {t : SchemeHashSpec.Domain}
    (ht : t ∈ queries L.hashes (answerPhase L.secretKey digest)) :
    t ∈ queries L.hashes (honestCallsOf L.seed) := by
  refine L.mem_queries_honestCallsOf_of_signerCalls
    (mem_queries_signerCalls_of_landed _ _ hland ?_)
  simp only [answerPhase, queries_bind, List.mem_append] at ht
  rcases ht with ht | ht | ht
  · exact mem_queries_indexCalls_of_forsOpen _ L.secretKey _ _ ht
  · exact mem_queries_indexCalls_of_layers _ L.secretKey _ ht
  · exfalso
    rcases hlayers : (simulateQ L.hashes (Concrete.sequenceLayers fun lay ↦
        Seeded.signLayer L.secretKey (digestIndex digest.2) lay :
      OracleComp SchemeHashSpec _)).run with _ | layers
    · rw [hlayers] at ht
      exact absurd ht (by simp [queries_pure])
    · rw [hlayers] at ht
      exact absurd ht (by simp [queries_pure])

/-- **The list of the honest SHAKE256 calls answers an honest call by the table's value**: the
first entry at the call's key is a derivation at the honest seed of the same domain, the call
itself. -/
theorem listShake_honestShakes {call : HashInput × ShakeRead}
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
    obtain ⟨parameter, domain, hinput⟩ := exists_keygenHashInput_of_mem_honestCallsOf L h
    obtain ⟨parameter', domain', hinput'⟩ := exists_keygenHashInput_of_mem_honestCallsOf L hc'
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

end SeededHashes

section data

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)

/-- **The ideal data's answer is the answer phase at the ideal key**, with the data's honest
answers. -/
theorem answerValue_coinData (digest : Randomness × MessageDigest) :
    answerValue (coinData π seed coins) digest =
      evalWithAnswerFn (fun _ ↦ pure (0 : HashOutput))
        (simulateQ (honestAnswers (coinData π seed coins))
          (answerPhase (coinSeeded seed coins).secretKey digest)) :=
  congrArg (evalWithAnswerFn _)
    (answerPhase_seed (unseeded (coinSeeded seed coins).secretKey)
      (coinSeeded seed coins).secretKey.seed (seedAgree_listShake _ _ _ _) digest)

/-- **The ideal data's answer at a landed index is the answer at the landing under the ideal
answers**: every call of the answer phase is an honest call, in the pool or the SHAKE256 list,
with its ideal value. -/
theorem answerValue_coinData_eq (digest : Randomness × MessageDigest)
    (hland : Landed (digestIndex digest.2)) :
    answerValue (coinData π seed coins) digest =
      (coinSeeded seed coins).answerSignature digest.1 (digestIndex digest.2)
        (digestLeaves digest.2) := by
  rw [answerValue_coinData, evalWithAnswerFn_simulateQ, ← SeededHashes.run_answerPhase]
  refine simulateQ_eq_of_forall_mem_queries (coinSeeded seed coins).hashes _ _ fun t ht ↦ ?_
  have hmem := (coinSeeded seed coins).mem_queries_honestCallsOf_of_answerPhase digest hland ht
  cases t with
  | inl input =>
    have hpool : input ∈ honestPool (coinSeeded seed coins) :=
      List.mem_filterMap.2 ⟨.inl input, hmem, rfl⟩
    show evalWithAnswerFn (fun _ : HashSpec.Domain ↦ (pure (0 : HashOutput) : Id _))
      (poolKeccak (honestValues (coinSeeded seed coins)) input) = _
    rw [poolKeccak_honestValues _ hpool, evalWithAnswerFn_pure]
    rfl
  | inr call =>
    show evalWithAnswerFn (fun _ : HashSpec.Domain ↦ (pure (0 : HashOutput) : Id _))
      (pure (listShake (honestShakes (coinSeeded seed coins)) call.1 call.2)) = _
    rw [evalWithAnswerFn_pure, (coinSeeded seed coins).listShake_honestShakes hmem]
    rfl

/-- **The ideal data's signing answer at a digest**: the answer at the landing when it is
landed, none otherwise, with the digest. -/
theorem signAnswerOf_coinData (digest : Randomness × MessageDigest) :
    signAnswerOf (coinData π seed coins) (some digest) =
      (if Landed (digestIndex digest.2) then
        (coinSeeded seed coins).answerSignature digest.1 (digestIndex digest.2)
          (digestLeaves digest.2)
      else none, some digest.2) := by
  simp only [signAnswerOf]
  split_ifs with hland
  · rw [answerValue_coinData_eq π seed coins digest hland]
  · rfl

end data

/-! ## The disclosed positions of a transcript -/

/-- The transcript extended by a request discloses the request's positions more. -/
theorem disclosedLog_append_singleton (L : SeededHashes) (log : SigningLog Message SigningAnswer)
    (message : Message) (answer : SigningAnswer) :
    disclosedLog L (log ++ [⟨message, answer⟩]) = disclosedLog L log ∪ disclosedOf L answer := by
  ext p
  simp only [disclosedLog, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, List.mem_append,
    List.mem_singleton, exists_prop, or_and_right, exists_or, exists_eq_left, or_assoc]

/-- A key's message position is never disclosed by a landing: the disclosed tree positions sit
below the roots. -/
theorem keyMessagePosition_not_mem_disclosedAt (L : SeededHashes) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (index : Index) (leaves : FTree → FLeaf) :
    keyMessagePosition lay tree leaf ∉ disclosedAt L index leaves := by
  unfold disclosedAt
  split_ifs with hlayers
  · rintro (⟨κ, h | ⟨z, h⟩⟩ | h)
    · unfold keyMessagePosition treePosition at h
      split_ifs at h
    · unfold keyMessagePosition treePosition forsPosition at h
      split_ifs at h
    · obtain ⟨lay', h⟩ := Set.mem_iUnion.1 h
      rcases h with ⟨chain, h⟩ | ⟨z, h⟩
      · unfold keyMessagePosition treePosition chainPosition at h
        split_ifs at h
      · by_cases hz : z.val < keptHeight lay'
        · rw [ite_eq_left hz] at h
          unfold keyMessagePosition at h
          split_ifs at h with hbelow
          · simp only [treePosition, ValuePosition.tree.injEq, Fin.mk.injEq] at h
            obtain ⟨hlay, -, hlevel, -⟩ := h
            subst hlay
            have hzlt := z.isLt
            have hle := layerHeight_le ⟨lay.val + 1, hbelow⟩
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hlevel
            omega
          · unfold treePosition at h
            cases h
        · rw [ite_eq_right hz] at h
          unfold keyMessagePosition treePosition surrogatePosition at h
          split_ifs at h
  · exact fun h ↦ h

/-! ## Covered inputs -/

/-- **The public inputs at `D` are covered by `disclosed`**: the label of the head block of every
public input at `D` is disclosed. -/
def InputsCovered (L : SeededHashes) (D : Set ValuePosition) (disclosed : Finset CoinName) : Prop :=
  ∀ input, L.PublicInput D input → cellLabel (headBlock input) ⊆ disclosed

theorem inputsCovered_mono (L : SeededHashes) {D D' : Set ValuePosition} (h : D ⊆ D')
    {disclosed : Finset CoinName} (hcov : InputsCovered L D' disclosed) :
    InputsCovered L D disclosed :=
  fun input hin ↦ hcov input (L.publicInput_mono h hin)

/-- The inputs public after a batch are covered once those before it and the batch are. -/
theorem inputsCovered_of_batch (L : SeededHashes) {D D' : Set ValuePosition} (h : D ⊆ D')
    {disclosed : Finset CoinName} (hcov : InputsCovered L D disclosed)
    (hbatch : ∀ input ∈ L.batchInputs D D', cellLabel (headBlock input) ⊆ disclosed) :
    InputsCovered L D' disclosed := by
  intro input hin
  rcases (L.publicInput_iff_of_subset h input).1 hin with hin | hin
  · exact hcov input hin
  · exact hbatch input hin

/-- Every trial of a reachable key at a disclosed message position is a public input. -/
theorem trialInput_publicInput (L : SeededHashes) {D : Set ValuePosition} (lay : Layer)
    {tree : TreeIndex} {leaf : LeafIndex} (htree : tree.val < 2 ^ treeBits lay)
    (hkept : Kept lay leaf) (hpos : keyMessagePosition lay tree leaf ∈ D) {counter : ℕ}
    (hc : counter < L.trialCount lay tree leaf) :
    L.PublicInput D (L.trialInput lay tree leaf counter) :=
  Or.inr ⟨lay, tree, leaf, htree, hkept, hpos, counter, hc, rfl⟩

/-- The trial coin of a counter is in the label of the trial's head block. -/
theorem trialCoin_mem_cellLabel_headBlock (L : SeededHashes) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (counter : ℕ) :
    trialCoin lay tree leaf counter ∈
      cellLabel (headBlock (L.trialInput lay tree leaf counter)) := by
  unfold SeededHashes.trialInput
  refine slotLabel_subset_cellLabel_headBlock L.parameter (.encoding lay tree leaf)
    (payload := L.keyMessage lay tree leaf ++ bytesBE 4 (BitVec.ofNat counterBits counter)) ?_ ?_
  · have h4 : (bytesBE 4 (BitVec.ofNat counterBits counter)).length = 4 := bytesBE_length 4 _
    simp only [List.length_append, SeededHashes.length_keyMessage, h4, payloadLength]
  · rw [occurrenceOf_encoding _ _ _ _ (SeededHashes.length_keyMessage _ _ _ _)]
    exact outputCoin_mem_slotLabel _ _

section covered

variable (seed : MasterSeed) {coins coins' : Coins} {D : Set ValuePosition}
  {disclosed : Finset CoinName} (hcov : InputsCovered (coinSeeded seed coins) D disclosed)
  (hagree : AgreeOn disclosed coins coins')
include hcov hagree

/-- **The trial coins of a reachable key at a disclosed message position agree.** -/
theorem agreeOn_trialCoins_of_covered (lay : Layer) {tree : TreeIndex} {leaf : LeafIndex}
    (htree : tree.val < 2 ^ treeBits lay) (hkept : Kept lay leaf)
    (hpos : keyMessagePosition lay tree leaf ∈ D) :
    AgreeOn (trialCoins (coinSeeded seed coins) lay tree leaf) coins coins' := by
  intro name hname
  obtain ⟨counter, hc, rfl⟩ := Finset.mem_image.1 hname
  rw [Finset.mem_range] at hc
  exact hagree _ (hcov _ (trialInput_publicInput _ lay htree hkept hpos hc)
    (trialCoin_mem_cellLabel_headBlock _ lay tree leaf counter))

/-- **The path's trial coins of a landed index whose key messages are disclosed agree.** -/
theorem agreeOn_pathCoins_of_covered {index : Index} (hland : Landed index)
    (hpath : pathPositions index ⊆ D) :
    AgreeOn (pathCoins (coinSeeded seed coins) index) coins coins' := by
  intro name hname
  obtain ⟨lay, -, hname⟩ := Finset.mem_biUnion.1 hname
  exact agreeOn_trialCoins_of_covered seed hcov hagree lay (treeIndexAt_lt_of_landed hland lay)
    (Completeness.kept_leafIndexAt index hland lay) (hpath ⟨lay, rfl⟩) name hname

/-- The positions an answer disclosed within `D` discloses agree. -/
theorem disclosedOf_coinSeeded_eq_of_covered (answer : SigningAnswer)
    (hsub : disclosedOf (coinSeeded seed coins) answer ⊆ D) :
    disclosedOf (coinSeeded seed coins) answer = disclosedOf (coinSeeded seed coins') answer := by
  obtain ⟨sig, _ | digest⟩ := answer
  · simp only [disclosedOf]
  · have hpath : pathPositions (digestIndex digest) ⊆ D := fun p hp ↦ hsub (Or.inl hp)
    simp only [disclosedOf]
    split_ifs with h
    · rw [disclosedAt_coinSeeded_eq_of_agreeOn seed _ _
        (agreeOn_pathCoins_of_covered seed hcov hagree h.2 hpath)]
    · rfl

omit hcov in
/-- **The positions a transcript discloses are the same under coins agreeing on a cover of its
public inputs.** -/
theorem disclosedLog_coinSeeded_eq_of_covered (log : SigningLog Message SigningAnswer)
    (hcov : InputsCovered (coinSeeded seed coins) (disclosedLog (coinSeeded seed coins) log)
      disclosed) :
    disclosedLog (coinSeeded seed coins) log = disclosedLog (coinSeeded seed coins') log := by
  unfold disclosedLog
  refine congrArg (fun positions ↦ {rootPosition} ∪ positions)
    (Set.iUnion_congr fun entry ↦ Set.iUnion_congr fun hentry ↦ ?_)
  exact disclosedOf_coinSeeded_eq_of_covered seed hcov hagree entry.2
    fun p hp ↦ Or.inr (Set.mem_iUnion₂.2 ⟨entry, hentry, hp⟩)

end covered

end leanSphincs.Quantum
