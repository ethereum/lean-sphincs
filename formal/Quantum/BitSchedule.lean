module

public import Quantum.BitLabel
public import Quantum.CoinSchedule

@[expose] public section

/-!
# The disclosure schedule under the ideal answers, bit by bit

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), towards the payload-keyed head cells.
`Quantum/CoinSchedule.lean` proves that the signer's answers and the disclosure schedule under
the ideal answers are read off whole coins; this file reads them off bit slots
(`Quantum/BitLabel.lean`), so that a disclosed secret discloses its window alone.

* **The answer phase**: a layer's signature, the FORS opening and the signer's answer at a
  landing are read off the path's trial coins and the bits of the positions the landing
  discloses (`layerSignature_coinSeeded_eq_of_agreeBits`,
  `forsOpening_coinSeeded_eq_of_agreeBits`, `answerSignature_coinSeeded_eq_of_agreeBits`).
* **Covered inputs** (`InputsCoveredBits`): the bit label of the head block of every public
  input at the disclosed positions is disclosed. Then the trial coins of a key whose message
  position is disclosed agree (`agreeOn_trialCoins_of_coveredBits`), the path's coins of an index
  whose key messages are disclosed agree (`agreeOn_pathCoins_of_coveredBits`), and the positions
  a transcript discloses are the same under the two coins
  (`disclosedLog_coinSeeded_eq_of_coveredBits`).

Status: no security theorem is proved here.
-/

open OracleComp OracleSpec Finset
open leanSphincs.Concrete (treeIndexAt leafIndexAt digestIndex digestLeaves)

namespace leanSphincs.Quantum

open SufCma

variable [Params]

/-- The bits of a chain position in range are the chain bits. -/
theorem positionBits_chainPosition (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chain : ChainIndex) {step : ℕ} (hstep : step < chainLength) :
    positionBits (chainPosition lay tree leaf chain step) = chainBits lay tree leaf chain step := by
  simp only [chainPosition, positionBits, Nat.mod_eq_of_lt hstep]

/-! ## The answer phase -/

section answer

variable (seed : MasterSeed) {coins coins' : Coins}

/-- **A layer's signature at a landing is read off the layer's trial coins and the bits of the
positions the landing discloses.** -/
theorem layerSignature_coinSeeded_eq_of_agreeBits {index : Index} (hland : Landed index)
    (leaves : FTree → FLeaf) (lay : Layer)
    (hlayers : ∀ lay, ((coinSeeded seed coins).layerSelect index lay).isSome)
    (hselect : AgreeOn (trialCoins (coinSeeded seed coins) lay (treeIndexAt index lay)
      (leafIndexAt index lay)) coins coins')
    (hvalues : ∀ p ∈ disclosedAt (coinSeeded seed coins) index leaves,
      AgreeBits (positionBits p) coins coins') :
    (coinSeeded seed coins).layerSignature index lay =
      (coinSeeded seed coins').layerSignature index lay := by
  rw [SeededHashes.layerSignature_eq, SeededHashes.layerSignature_eq,
    ← layerSelect_coinSeeded_eq_of_agreeOn seed index lay hselect]
  obtain ⟨selected, hsel⟩ := Option.isSome_iff_exists.1 (hlayers lay)
  rw [hsel]
  have hdisc : ∀ p ∈ layerDisclosed lay (treeIndexAt index lay) (leafIndexAt index lay)
      selected.2, AgreeBits (positionBits p) coins coins' :=
    fun p hp ↦ hvalues p
      (SeededHashes.mem_disclosedAt_of_mem_layerDisclosed _ hlayers leaves lay hsel hp)
  rw [Option.map_some, Option.map_some]
  refine congrArg some ?_
  rw [LayerSignature.mk.injEq]
  refine ⟨rfl, ?_, ?_⟩
  · funext chain
    refine chainValue_coinSeeded_eq_of_agreeBits seed lay _ _ chain _ ?_
    rw [← positionBits_chainPosition lay _ _ chain (selected.2 chain).isLt]
    exact hdisc _ (Or.inl ⟨chain, rfl⟩)
  · rw [SeededHashes.layerPath_of_landed _ hland lay, SeededHashes.layerPath_of_landed _ hland lay]
    funext z
    rw [SeededHashes.treePath_eq_valueAt, SeededHashes.treePath_eq_valueAt]
    exact valueAt_coinSeeded_eq_of_agreeBits seed _ (hdisc _ (Or.inr ⟨z, rfl⟩))

/-- **The FORS opening at a landing is read off the bits of the positions it discloses.** -/
theorem forsOpening_coinSeeded_eq_of_agreeBits (index : Index) (leaves : FTree → FLeaf)
    (hvalues : ∀ p ∈ forsDisclosed index leaves, AgreeBits (positionBits p) coins coins') :
    (coinSeeded seed coins).forsOpening index leaves =
      (coinSeeded seed coins').forsOpening index leaves := by
  funext κ
  have hpath : ∀ z, ((coinSeeded seed coins).treeOpening index κ (leaves κ)).path z =
      ((coinSeeded seed coins').treeOpening index κ (leaves κ)).path z := fun z ↦ by
    rw [SeededHashes.treeOpening_path_eq_valueAt, SeededHashes.treeOpening_path_eq_valueAt]
    exact valueAt_coinSeeded_eq_of_agreeBits seed _ (hvalues _ ⟨κ, Or.inr ⟨z, rfl⟩⟩)
  have hsecret : (coinSeeded seed coins).forsSecret index κ (leaves κ) =
      (coinSeeded seed coins').forsSecret index κ (leaves κ) :=
    valueAt_coinSeeded_eq_of_agreeBits seed (.forsSecret index κ (leaves κ))
      (hvalues _ ⟨κ, Or.inl rfl⟩)
  exact treeOpening_ext hsecret hpath

/-- **The answer at a landed index is read off the path's trial coins and the bits of the
positions the landing discloses.** -/
theorem answerSignature_coinSeeded_eq_of_agreeBits (randomness : Randomness) {index : Index}
    (hland : Landed index) (leaves : FTree → FLeaf)
    (hselect : AgreeOn (pathCoins (coinSeeded seed coins) index) coins coins')
    (hvalues : ∀ p ∈ disclosedAt (coinSeeded seed coins) index leaves,
      AgreeBits (positionBits p) coins coins') :
    (coinSeeded seed coins).answerSignature randomness index leaves =
      (coinSeeded seed coins').answerSignature randomness index leaves := by
  have hlayers' : ∀ lay, (coinSeeded seed coins).layerSelect index lay =
      (coinSeeded seed coins').layerSelect index lay :=
    fun lay ↦ layerSelect_coinSeeded_eq_of_agreeOn seed index lay
      (hselect.mono (trialCoins_subset_pathCoins _ index lay))
  by_cases hlayers : ∀ lay, ((coinSeeded seed coins).layerSelect index lay).isSome
  · have hsig : ∀ lay, (coinSeeded seed coins).layerSignature index lay =
        (coinSeeded seed coins').layerSignature index lay :=
      fun lay ↦ layerSignature_coinSeeded_eq_of_agreeBits seed hland leaves lay hlayers
        (hselect.mono (trialCoins_subset_pathCoins _ index lay)) hvalues
    have hfors := forsOpening_coinSeeded_eq_of_agreeBits seed index leaves fun p hp ↦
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

/-! ## Covered inputs -/

/-- **The public inputs at `D` are covered by the disclosed bits**: the bit label of the head
block of every public input at `D` is disclosed. -/
def InputsCoveredBits (L : SeededHashes) (D : Set ValuePosition) (disclosed : Finset BitSlot) :
    Prop :=
  ∀ input, L.PublicInput D input → cellBits (headBlock input) ⊆ disclosed

theorem inputsCoveredBits_mono (L : SeededHashes) {D D' : Set ValuePosition} (h : D ⊆ D')
    {disclosed : Finset BitSlot} (hcov : InputsCoveredBits L D' disclosed) :
    InputsCoveredBits L D disclosed :=
  fun input hin ↦ hcov input (L.publicInput_mono h hin)

/-- The inputs public after a batch are covered once those before it and the batch are. -/
theorem inputsCoveredBits_of_batch (L : SeededHashes) {D D' : Set ValuePosition} (h : D ⊆ D')
    {disclosed : Finset BitSlot} (hcov : InputsCoveredBits L D disclosed)
    (hbatch : ∀ input ∈ L.batchInputs D D', cellBits (headBlock input) ⊆ disclosed) :
    InputsCoveredBits L D' disclosed := by
  intro input hin
  rcases (L.publicInput_iff_of_subset h input).1 hin with hin | hin
  · exact hcov input hin
  · exact hbatch input hin

/-- The bits of the trial coin of a counter are in the bit label of the trial's head block. -/
theorem nameBits_trialCoin_subset_cellBits_headBlock (L : SeededHashes) (lay : Layer)
    (tree : TreeIndex) (leaf : LeafIndex) (counter : ℕ) :
    nameBits (trialCoin lay tree leaf counter) ⊆
      cellBits (headBlock (L.trialInput lay tree leaf counter)) := by
  unfold SeededHashes.trialInput
  refine (nameBits_outputCoin_subset_slotBits (.encoding lay tree leaf) _).trans ?_
  refine slotBits_subset_cellBits_headBlock L.parameter (domain := .encoding lay tree leaf) trivial
    (payload := L.keyMessage lay tree leaf ++ bytesBE 4 (BitVec.ofNat counterBits counter)) ?_
    |>.trans' (le_of_eq ?_)
  · have h4 : (bytesBE 4 (BitVec.ofNat counterBits counter)).length = 4 := bytesBE_length 4 _
    simp only [List.length_append, SeededHashes.length_keyMessage, h4, payloadLength]
  · rw [occurrenceOf_encoding _ _ _ _ (SeededHashes.length_keyMessage _ _ _ _)]
    rfl

section covered

variable (seed : MasterSeed) {coins coins' : Coins} {D : Set ValuePosition}
  {disclosed : Finset BitSlot} (hcov : InputsCoveredBits (coinSeeded seed coins) D disclosed)
  (hagree : AgreeBits disclosed coins coins')
include hcov hagree

/-- **The trial coins of a reachable key at a disclosed message position agree.** -/
theorem agreeOn_trialCoins_of_coveredBits (lay : Layer) {tree : TreeIndex} {leaf : LeafIndex}
    (htree : tree.val < 2 ^ treeBits lay) (hkept : Kept lay leaf)
    (hpos : keyMessagePosition lay tree leaf ∈ D) :
    AgreeOn (trialCoins (coinSeeded seed coins) lay tree leaf) coins coins' := by
  intro name hname
  obtain ⟨counter, hc, rfl⟩ := Finset.mem_image.1 hname
  rw [Finset.mem_range] at hc
  exact coin_eq_of_agreeBits hagree
    ((nameBits_trialCoin_subset_cellBits_headBlock _ lay tree leaf counter).trans
      (hcov _ (trialInput_publicInput _ lay htree hkept hpos hc)))

/-- **The path's trial coins of a landed index whose key messages are disclosed agree.** -/
theorem agreeOn_pathCoins_of_coveredBits {index : Index} (hland : Landed index)
    (hpath : pathPositions index ⊆ D) :
    AgreeOn (pathCoins (coinSeeded seed coins) index) coins coins' := by
  intro name hname
  obtain ⟨lay, -, hname⟩ := Finset.mem_biUnion.1 hname
  exact agreeOn_trialCoins_of_coveredBits seed hcov hagree lay (treeIndexAt_lt_of_landed hland lay)
    (Completeness.kept_leafIndexAt index hland lay) (hpath ⟨lay, rfl⟩) name hname

/-- The positions an answer disclosed within `D` discloses agree. -/
theorem disclosedOf_coinSeeded_eq_of_coveredBits (answer : SigningAnswer)
    (hsub : disclosedOf (coinSeeded seed coins) answer ⊆ D) :
    disclosedOf (coinSeeded seed coins) answer = disclosedOf (coinSeeded seed coins') answer := by
  obtain ⟨sig, _ | digest⟩ := answer
  · simp only [disclosedOf]
  · have hpath : pathPositions (digestIndex digest) ⊆ D := fun p hp ↦ hsub (Or.inl hp)
    simp only [disclosedOf]
    split_ifs with h
    · rw [disclosedAt_coinSeeded_eq_of_agreeOn seed _ _
        (agreeOn_pathCoins_of_coveredBits seed hcov hagree h.2 hpath)]
    · rfl

omit hcov in
/-- **The positions a transcript discloses are the same under coins agreeing on a bit cover of
its public inputs.** -/
theorem disclosedLog_coinSeeded_eq_of_coveredBits (log : SigningLog Message SigningAnswer)
    (hcov : InputsCoveredBits (coinSeeded seed coins) (disclosedLog (coinSeeded seed coins) log)
      disclosed) :
    disclosedLog (coinSeeded seed coins) log = disclosedLog (coinSeeded seed coins') log := by
  unfold disclosedLog
  refine congrArg (fun positions ↦ {rootPosition} ∪ positions)
    (Set.iUnion_congr fun entry ↦ Set.iUnion_congr fun hentry ↦ ?_)
  exact disclosedOf_coinSeeded_eq_of_coveredBits seed hcov hagree entry.2
    fun p hp ↦ Or.inr (Set.mem_iUnion₂.2 ⟨entry, hentry, hp⟩)

end covered

end leanSphincs.Quantum

end
