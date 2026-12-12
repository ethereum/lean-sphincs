module

public import Quantum.BitConsumers
public import Quantum.BatchAgreement

@[expose] public section

/-!
# The agreement of the batches, bit by bit

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), towards the payload-keyed head cells.
`Quantum/BatchAgreement.lean` proves that the batch of program calls a request makes agrees
under two coins up to the first input whose label is not disclosed. This file proves it for the
bit labels (`Quantum/BitLabel.lean`):

* `PrefixAgreeOn`: the prefix agreement of two lists under a label into any slots, with the
  bookkeeping of `PrefixAgree` (`refl`, `append`, `eq_of_covered`, `flatMap`, `map`);
* **the bit label of an input** (`inputBits`): the bit label of its head block, the same for the
  trials of a key and the inputs of a structural slot under any two hashes
  (`cellBits_headBlock_trialInput`, `cellBits_headBlock_slotInput`), containing the bits of the
  input's own coins (`ownBits_subset_inputBits`);
* **the batch inputs of a request agree up to the first uncovered input**
  (`prefixAgree_batchInputs_coinData_bits`), and once the whole batch is covered the ideal
  data's answer is the same (`signAnswerOf_coinData_eq_of_batch_coveredBits`).

Status: no security theorem is proved here.
-/

open OracleComp OracleSpec Finset
open leanSphincs.Concrete (treeIndexAt leafIndexAt digestIndex digestLeaves)

namespace leanSphincs.Quantum

open SufCma

/-! ## Prefix agreement under any label -/

/-- **Two lists agree up to the first uncovered element** under a label into slots: element by
element the labels are equal, and as long as the label is disclosed the elements are equal and
the rest agree. -/
inductive PrefixAgreeOn {α Slot : Type} (label : α → Finset Slot) (disclosed : Finset Slot) :
    List α → List α → Prop
  | nil : PrefixAgreeOn label disclosed [] []
  | cons (x x' : α) (rest rest' : List α) (hlabel : label x = label x')
      (heq : label x ⊆ disclosed → x = x')
      (h : label x ⊆ disclosed → PrefixAgreeOn label disclosed rest rest') :
      PrefixAgreeOn label disclosed (x :: rest) (x' :: rest')

section prefixAgree

variable {α Slot : Type} (label : α → Finset Slot) (disclosed : Finset Slot)

theorem PrefixAgreeOn.refl : ∀ l : List α, PrefixAgreeOn label disclosed l l
  | [] => .nil
  | x :: rest => .cons x x rest rest rfl (fun _ ↦ rfl) fun _ ↦ PrefixAgreeOn.refl rest

/-- Agreement passes to appended lists once the first list is covered. -/
theorem PrefixAgreeOn.append {l₁ l₁' l₂ l₂' : List α} (h₁ : PrefixAgreeOn label disclosed l₁ l₁') :
    ((∀ x ∈ l₁, label x ⊆ disclosed) → PrefixAgreeOn label disclosed l₂ l₂') →
      PrefixAgreeOn label disclosed (l₁ ++ l₂) (l₁' ++ l₂') := by
  induction h₁ with
  | nil => exact fun h₂ ↦ h₂ fun x hx ↦ (List.not_mem_nil hx).elim
  | cons x x' rest rest' hlabel heq h ih =>
    intro h₂
    refine .cons x x' _ _ hlabel heq fun hx ↦ ih hx fun hrest ↦ h₂ fun z hz ↦ ?_
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hx
    · exact hrest z hz

/-- Two lists agreeing up to the first uncovered element are equal when every element is
covered. -/
theorem PrefixAgreeOn.eq_of_covered {l l' : List α} (h : PrefixAgreeOn label disclosed l l') :
    (∀ x ∈ l, label x ⊆ disclosed) → l = l' := by
  induction h with
  | nil => exact fun _ ↦ rfl
  | cons x x' rest rest' hlabel heq h ih =>
    intro hcov
    have hx := hcov x (List.mem_cons_self ..)
    rw [heq hx, ih hx fun y hy ↦ hcov y (List.mem_cons_of_mem _ hy)]

theorem PrefixAgreeOn.flatMap {β : Type} (l : List β) {f f' : β → List α}
    (h : ∀ b ∈ l, PrefixAgreeOn label disclosed (f b) (f' b)) :
    PrefixAgreeOn label disclosed (l.flatMap f) (l.flatMap f') := by
  induction l with
  | nil => exact .nil
  | cons b rest ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h b (List.mem_cons_self ..)).append _ _ fun _ ↦
      ih fun b' hb' ↦ h b' (List.mem_cons_of_mem _ hb')

theorem PrefixAgreeOn.map {β : Type} (l : List β) {f f' : β → α}
    (h : ∀ b ∈ l, label (f b) = label (f' b) ∧ (label (f b) ⊆ disclosed → f b = f' b)) :
    PrefixAgreeOn label disclosed (l.map f) (l.map f') := by
  induction l with
  | nil => exact .nil
  | cons b rest ih =>
    rw [List.map_cons, List.map_cons]
    exact .cons _ _ _ _ (h b (List.mem_cons_self ..)).1 (h b (List.mem_cons_self ..)).2 fun _ ↦
      ih fun b' hb' ↦ h b' (List.mem_cons_of_mem _ hb')

end prefixAgree

variable [Params]

/-! ## The bit label of an input -/

/-- **The bit label of an honest input**: the bit label of the cell its first ideal port
programs. -/
noncomputable abbrev inputBits (input : HashInput) : Finset BitSlot := cellBits (headBlock input)

theorem cellBits_headBlock_congr {input input' : HashInput}
    (hfields : cellFields (headBlock input) = cellFields (headBlock input'))
    (hocc : cellOccurrence (headBlock input) = cellOccurrence (headBlock input')) :
    cellBits (headBlock input) = cellBits (headBlock input') := by
  ext slot
  rw [mem_cellBits, mem_cellBits, hfields, hocc]

/-- The bit label of a trial depends on the key and the counter alone. -/
theorem cellBits_headBlock_trialInput (L L' : SeededHashes) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (counter : ℕ) :
    cellBits (headBlock (L.trialInput lay tree leaf counter)) =
      cellBits (headBlock (L'.trialInput lay tree leaf counter)) := by
  unfold SeededHashes.trialInput
  refine cellBits_headBlock_congr ?_ ?_
  · rw [cellFields_headBlock, cellFields_headBlock]
  · rw [cellOccurrence_headBlock _ _ (length_trialPayload L lay tree leaf counter),
      cellOccurrence_headBlock _ _ (length_trialPayload L' lay tree leaf counter),
      occurrenceOf_encoding _ _ _ _ (SeededHashes.length_keyMessage _ lay tree leaf),
      occurrenceOf_encoding _ _ _ _ (SeededHashes.length_keyMessage _ lay tree leaf)]

/-- The bit label of a structural slot's input depends on the slot alone. -/
theorem cellBits_headBlock_slotInput (L L' : SeededHashes) {domain : HashDomain}
    (hd : ∀ lay tree leaf, domain ≠ .encoding lay tree leaf) :
    cellBits (headBlock (slotInput L.parameter L.valueAt (.hash domain))) =
      cellBits (headBlock (slotInput L'.parameter L'.valueAt (.hash domain))) := by
  simp only [slotInput]
  refine cellBits_headBlock_congr ?_ ?_
  · rw [cellFields_headBlock, cellFields_headBlock]
  · rw [cellOccurrence_headBlock_of_ne _ hd, cellOccurrence_headBlock_of_ne _ hd,
      occurrenceOf_tweakableHashInput_ne _ hd, occurrenceOf_tweakableHashInput_ne _ hd]

/-- **The bits of the own coins of a batch input are in its bit label.** -/
theorem ownBits_subset_inputBits (L : SeededHashes) {D D' : Set ValuePosition}
    {input : HashInput} (hin : input ∈ L.batchInputs D D') :
    bitsOf (ownCoins (slotFields input) (occurrenceOf input)) ⊆ inputBits input := by
  rcases (L.mem_batchInputs_iff D D' input).1 hin with
    ⟨lay, tree, leaf, -, -, -, -, counter, -, rfl⟩ | ⟨s, hs, -, rfl⟩
  · unfold SeededHashes.trialInput
    rw [slotFields_tweakableHashInput]
    exact (ownBits_subset_slotBits _ _).trans
      (slotBits_subset_cellBits_headBlock _ (by trivial)
        (length_trialPayload L lay tree leaf counter))
  · obtain ⟨domain, rfl, hd⟩ := exists_domain_of_mem_public hs
    simp only [slotInput]
    rw [slotFields_tweakableHashInput]
    exact (ownBits_subset_slotBits _ _).trans
      (slotBits_subset_cellBits_headBlock _ (SeededHashes.inRange_of_inTable hs.1)
        (length_slotPayloadFrom _ hd))

/-! ## The batch inputs under two coins -/

section batch

variable (seed : MasterSeed) {coins coins' : Coins} {disclosed : Finset BitSlot}
  (hbase : bitsOf base ⊆ disclosed) (hagree : AgreeBits disclosed coins coins')
include hbase hagree

/-- **The trials of a counter search agree up to the first uncovered trial.** -/
theorem prefixAgree_trialList_bits (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    ∀ attempts counter : ℕ,
      PrefixAgreeOn inputBits disclosed
        ((coinSeeded seed coins).trialList lay tree leaf attempts counter)
        ((coinSeeded seed coins').trialList lay tree leaf attempts counter)
  | 0, _ => .nil
  | attempts + 1, counter => by
    simp only [SeededHashes.trialList]
    refine .cons _ _ _ _ (cellBits_headBlock_trialInput _ _ lay tree leaf counter)
      (fun hcov ↦ ?_) (fun hcov ↦ ?_)
    · exact trialInput_coinSeeded_eq_of_agreeBits seed lay tree leaf counter (hagree.mono hbase)
        (hagree.mono ((payloadBits_subset_slotBits _ _).trans
          ((slotBits_subset_cellBits_headBlock _ (by trivial)
            (length_trialPayload (coinSeeded seed coins) lay tree leaf counter)).trans hcov)))
    · have hcoin : coins (trialCoin lay tree leaf counter) =
          coins' (trialCoin lay tree leaf counter) :=
        coin_eq_of_agreeBits hagree
          ((nameBits_trialCoin_subset_cellBits_headBlock _ lay tree leaf counter).trans hcov)
      rw [encoding_coinSeeded_eq_of_agree seed lay tree leaf
        (SeededHashes.length_keyMessage (coinSeeded seed coins) lay tree leaf)
        (SeededHashes.length_keyMessage (coinSeeded seed coins') lay tree leaf) hcoin]
      split_ifs
      · exact .nil
      · exact prefixAgree_trialList_bits lay tree leaf attempts (counter + 1)

/-- **The trials of a layer agree up to the first uncovered trial**, when the key messages
disclosed are the same. -/
theorem prefixAgree_layerTrials_bits (D D₁ D₂ : Set ValuePosition)
    (hkeys : ∀ lay tree leaf,
      keyMessagePosition lay tree leaf ∈ D₁ ↔ keyMessagePosition lay tree leaf ∈ D₂)
    (lay : Layer) :
    PrefixAgreeOn inputBits disclosed ((coinSeeded seed coins).layerTrials D D₁ lay)
      ((coinSeeded seed coins').layerTrials D D₂ lay) := by
  unfold SeededHashes.layerTrials
  refine PrefixAgreeOn.flatMap _ _ _ fun tree _ ↦ PrefixAgreeOn.flatMap _ _ _ fun leaf _ ↦ ?_
  by_cases hc : keyMessagePosition lay tree leaf ∈ D₁ ∧ keyMessagePosition lay tree leaf ∉ D
  · rw [ite_eq_left hc, ite_eq_left ⟨(hkeys lay tree leaf).1 hc.1, hc.2⟩,
      SeededHashes.keyTrials_eq_trialList, SeededHashes.keyTrials_eq_trialList]
    exact prefixAgree_trialList_bits seed hbase hagree lay tree leaf _ _
  · rw [ite_eq_right hc, ite_eq_right fun h ↦ hc ⟨(hkeys lay tree leaf).2 h.1, h.2⟩]
    exact .nil

open scoped Classical in
/-- **The inputs of the slots public at `D'` and not at `D` agree up to the first uncovered
one.** -/
theorem prefixAgree_slotInputs_bits (D D' : Set ValuePosition) :
    PrefixAgreeOn inputBits disclosed
      ((allSlots.filter fun s ↦ s ∈ Public D' ∧ s ∉ Public D).map
        (slotInput (coinSeeded seed coins).parameter (coinSeeded seed coins).valueAt))
      ((allSlots.filter fun s ↦ s ∈ Public D' ∧ s ∉ Public D).map
        (slotInput (coinSeeded seed coins').parameter (coinSeeded seed coins').valueAt)) := by
  refine PrefixAgreeOn.map _ _ _ fun s hs ↦ ?_
  simp only [List.mem_filter, decide_eq_true_eq] at hs
  obtain ⟨domain, rfl, hd⟩ := exists_domain_of_mem_public hs.2.1
  refine ⟨cellBits_headBlock_slotInput _ _ hd, fun hcov ↦ ?_⟩
  exact slotInput_coinSeeded_eq_of_agreeBits seed domain (hagree.mono hbase)
    (hagree.mono ((payloadBits_subset_slotBits _ _).trans
      ((slotBits_subset_cellBits_headBlock _ (SeededHashes.inRange_of_inTable hs.2.1.1)
        (length_slotPayloadFrom _ hd)).trans hcov)))

/-- **A batch agrees up to the first uncovered input**: the trials when the key messages
disclosed are the same, the slots when the positions disclosed are the same once every trial
is covered. -/
theorem prefixAgree_batchInputs_bits (D D₁ D₂ : Set ValuePosition)
    (hkeys : ∀ lay tree leaf,
      keyMessagePosition lay tree leaf ∈ D₁ ↔ keyMessagePosition lay tree leaf ∈ D₂)
    (hslots : (∀ input ∈ (List.finRange numLayers).reverse.flatMap
      ((coinSeeded seed coins).layerTrials D D₁), inputBits input ⊆ disclosed) → D₁ = D₂) :
    PrefixAgreeOn inputBits disclosed ((coinSeeded seed coins).batchInputs D D₁)
      ((coinSeeded seed coins').batchInputs D D₂) := by
  unfold SeededHashes.batchInputs
  refine PrefixAgreeOn.append _ _ (PrefixAgreeOn.flatMap _ _ _ fun lay _ ↦
    prefixAgree_layerTrials_bits seed hbase hagree D D₁ D₂ hkeys lay) fun hcov ↦ ?_
  obtain rfl := hslots hcov
  exact prefixAgree_slotInputs_bits seed hbase hagree D D₁

end batch

section request

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) {coins coins' : Coins}
  {disclosed : Finset BitSlot} (hbase : bitsOf base ⊆ disclosed)
  (hagree : AgreeBits disclosed coins coins') (log : SigningLog Message SigningAnswer)
  (hcov : InputsCoveredBits (coinSeeded seed coins) (disclosedLog (coinSeeded seed coins) log)
    disclosed)
  (message : Message)
include hbase hagree hcov

/-- **The batch inputs of a request under the ideal data agree up to the first uncovered
input**, at coins agreeing on a bit cover of the transcript's public inputs. -/
theorem prefixAgree_batchInputs_coinData_bits (digest : Option (Randomness × MessageDigest)) :
    PrefixAgreeOn inputBits disclosed
      ((coinSeeded seed coins).batchInputs (disclosedLog (coinSeeded seed coins) log)
        (disclosedLog (coinSeeded seed coins)
          (log ++ [⟨message, signAnswerOf (coinData π seed coins) digest⟩])))
      ((coinSeeded seed coins').batchInputs (disclosedLog (coinSeeded seed coins') log)
        (disclosedLog (coinSeeded seed coins')
          (log ++ [⟨message, signAnswerOf (coinData π seed coins') digest⟩]))) := by
  have hlog := disclosedLog_coinSeeded_eq_of_coveredBits seed hagree log hcov
  rw [disclosedLog_append_singleton, disclosedLog_append_singleton, ← hlog]
  cases digest with
  | none =>
    simp only [signAnswerOf, disclosedOf, Set.union_empty]
    exact prefixAgree_batchInputs_bits seed hbase hagree _ _ _ (fun _ _ _ ↦ Iff.rfl) fun _ ↦ rfl
  | some digest =>
    rw [signAnswerOf_coinData, signAnswerOf_coinData]
    simp only [disclosedOf]
    refine prefixAgree_batchInputs_bits seed hbase hagree _ _ _ (fun lay tree leaf ↦ ?_)
      fun htrials ↦ ?_
    · exact (mem_union_iff_of_not_mem
        (keyMessagePosition_not_mem_ite _ lay tree leaf _ _ _)).trans
        (mem_union_iff_of_not_mem (keyMessagePosition_not_mem_ite _ lay tree leaf _ _ _)).symm
    · by_cases hland : Landed (digestIndex digest.2)
      · have hpath : AgreeOn (pathCoins (coinSeeded seed coins) (digestIndex digest.2))
            coins coins' := by
          intro name hname
          obtain ⟨lay, -, hname⟩ := Finset.mem_biUnion.1 hname
          obtain ⟨counter, hc, rfl⟩ := Finset.mem_image.1 hname
          rw [Finset.mem_range] at hc
          have htree := treeIndexAt_lt_of_landed hland lay
          have hkept := Completeness.kept_leafIndexAt _ hland lay
          by_cases hD : keyMessagePosition lay (treeIndexAt (digestIndex digest.2) lay)
              (leafIndexAt (digestIndex digest.2) lay) ∈
                disclosedLog (coinSeeded seed coins) log
          · exact agreeOn_trialCoins_of_coveredBits seed hcov hagree lay htree hkept hD _
              (trialCoin_mem_trialCoins _ _ _ _ hc)
          · refine coin_eq_of_agreeBits hagree
              ((nameBits_trialCoin_subset_cellBits_headBlock (coinSeeded seed coins) lay _ _
                counter).trans (htrials _ ?_))
            simp only [List.mem_flatMap, List.mem_reverse, List.mem_finRange, true_and]
            refine ⟨lay, ?_⟩
            rw [SeededHashes.mem_layerTrials_iff]
            exact ⟨_, _, htree, hkept, Or.inr (Or.inl ⟨lay, rfl⟩), hD, counter, hc, rfl⟩
        have hsel : ∀ lay, (coinSeeded seed coins).layerSelect (digestIndex digest.2) lay =
            (coinSeeded seed coins').layerSelect (digestIndex digest.2) lay :=
          fun lay ↦ layerSelect_coinSeeded_eq_of_agreeOn seed _ lay
            (hpath.mono (trialCoins_subset_pathCoins _ _ lay))
        rw [ite_eq_left hland, ite_eq_left hland]
        have hsome : ((coinSeeded seed coins).answerSignature digest.1 (digestIndex digest.2)
              (digestLeaves digest.2)).isSome ↔
            ((coinSeeded seed coins').answerSignature digest.1 (digestIndex digest.2)
              (digestLeaves digest.2)).isSome := by
          rw [SeededHashes.answerSignature_isSome_iff, SeededHashes.answerSignature_isSome_iff]
          simp only [hsel]
        have hX : (if ((coinSeeded seed coins).answerSignature digest.1 (digestIndex digest.2)
                (digestLeaves digest.2)).isSome ∧ Landed (digestIndex digest.2) then
              disclosedAt (coinSeeded seed coins) (digestIndex digest.2) (digestLeaves digest.2)
            else ∅) =
            (if ((coinSeeded seed coins').answerSignature digest.1 (digestIndex digest.2)
                (digestLeaves digest.2)).isSome ∧ Landed (digestIndex digest.2) then
              disclosedAt (coinSeeded seed coins') (digestIndex digest.2) (digestLeaves digest.2)
            else ∅) := by
          rw [disclosedAt_coinSeeded_eq_of_agreeOn seed _ _ hpath]
          by_cases h : ((coinSeeded seed coins').answerSignature digest.1 (digestIndex digest.2)
              (digestLeaves digest.2)).isSome ∧ Landed (digestIndex digest.2)
          · rw [ite_eq_left ⟨hsome.2 h.1, h.2⟩, ite_eq_left h]
          · rw [ite_eq_right fun h' ↦ h ⟨hsome.1 h'.1, h'.2⟩, ite_eq_right h]
        rw [hX]
      · rw [ite_eq_right hland, ite_eq_right hland,
          ite_eq_right fun h ↦ hland h.2, ite_eq_right fun h ↦ hland h.2]

omit hbase in
/-- **Once the whole batch of a request is covered, the ideal data's answer is the same under
the two coins.** -/
theorem signAnswerOf_coinData_eq_of_batch_coveredBits
    (digest : Option (Randomness × MessageDigest))
    (hbatch : ∀ input ∈ (coinSeeded seed coins).batchInputs
      (disclosedLog (coinSeeded seed coins) log)
      (disclosedLog (coinSeeded seed coins)
        (log ++ [⟨message, signAnswerOf (coinData π seed coins) digest⟩])),
      inputBits input ⊆ disclosed) :
    signAnswerOf (coinData π seed coins) digest = signAnswerOf (coinData π seed coins') digest := by
  cases digest with
  | none => simp only [signAnswerOf]
  | some digest =>
    have hcov' := inputsCoveredBits_of_batch (coinSeeded seed coins)
      (disclosedLog_subset_append _ _ _) hcov hbatch
    refine signAnswerOf_coinData_eq_of_coveredBits seed π hagree digest ?_ hcov'
    rw [disclosedLog_append_singleton]
    exact Set.subset_union_right

end request

end leanSphincs.Quantum

end
