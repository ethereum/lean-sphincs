module

public import Quantum.CoinConsumers
public import Quantum.GameSupport

@[expose] public section

/-!
# The agreement of the disclosure batches

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), adaptive part. The ideal game programs
the disclosure batch of every request (`coinData`, `Quantum/CoinTable.lean`), input by input,
the first port of an input programming its head block. Under two coins agreeing on a disclosed
set of coin names the batches need not be equal: the first input whose head block's label is
not disclosed may differ, and its port leaves the label. This file proves that **the two batches
agree up to that input**.

* **Agreement up to the first uncovered element** (`PrefixAgree`): two lists with the same
  labels element by element, equal as long as the labels are disclosed. It is reflexive, passes
  to appended lists once the first list is covered, to the flat map and map of a list, and gives
  equality when every element is covered (`PrefixAgree.append`, `PrefixAgree.flatMap`,
  `PrefixAgree.map`, `PrefixAgree.eq_of_covered`).
* **The label of an input** (`inputLabel`, the label of its head block) depends on the input's
  fields and occurrence alone (`cellLabel_headBlock_trialInput`, `cellLabel_headBlock_slotInput`),
  and contains the input's own coins (`ownCoins_subset_inputLabel`).
* **The trials of a key in order** (`trialList`, `keyTrials_eq_trialList`) agree up to the first
  uncovered trial (`prefixAgree_trialList`): a covered trial has its encoding's coin disclosed,
  which decides whether the search goes on.
* **The batch of a request** (`prefixAgree_batchInputs`, `prefixAgree_batchInputs_coinData`):
  the trials first, by layer, whose keys are decided by the key messages the request discloses,
  the same under the two coins (`keyMessagePosition_not_mem_disclosedAt`); then the slots, the
  same once every trial is covered, since the trial coins of the path decide the selection and
  with it the positions the answer discloses. Once the whole batch is covered the answer is the
  same under the two coins (`signAnswerOf_coinData_eq_of_batch_covered`).

**Status.** Deterministic bookkeeping about the ideal data; the agreement of the game's runs and
the lazy sampling of the coins are later parts, and no security theorem is proved here.
-/

open OracleComp OracleSpec Finset
open leanSphincs.Concrete (treeIndexAt leafIndexAt digestIndex digestLeaves)

namespace leanSphincs.Quantum

open SufCma

variable [Params]

/-! ## Agreement up to the first uncovered element -/

/-- **Two lists agree up to the first uncovered element**: element by element the labels are the
same, and as long as an element's label is inside `disclosed` the elements are the same and the
rest agree. -/
inductive PrefixAgree {α : Type} (label : α → Finset CoinName) (disclosed : Finset CoinName) :
    List α → List α → Prop
  | nil : PrefixAgree label disclosed [] []
  | cons (x x' : α) (rest rest' : List α) (hlabel : label x = label x')
      (heq : label x ⊆ disclosed → x = x')
      (h : label x ⊆ disclosed → PrefixAgree label disclosed rest rest') :
      PrefixAgree label disclosed (x :: rest) (x' :: rest')

section prefixAgree

variable {α : Type} (label : α → Finset CoinName) (disclosed : Finset CoinName)

theorem PrefixAgree.refl : ∀ l : List α, PrefixAgree label disclosed l l
  | [] => .nil
  | x :: rest => .cons x x rest rest rfl (fun _ ↦ rfl) fun _ ↦ PrefixAgree.refl rest

/-- Agreement passes to appended lists once the first list is covered. -/
theorem PrefixAgree.append {l₁ l₁' l₂ l₂' : List α} (h₁ : PrefixAgree label disclosed l₁ l₁') :
    ((∀ x ∈ l₁, label x ⊆ disclosed) → PrefixAgree label disclosed l₂ l₂') →
      PrefixAgree label disclosed (l₁ ++ l₂) (l₁' ++ l₂') := by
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
theorem PrefixAgree.eq_of_covered {l l' : List α} (h : PrefixAgree label disclosed l l') :
    (∀ x ∈ l, label x ⊆ disclosed) → l = l' := by
  induction h with
  | nil => exact fun _ ↦ rfl
  | cons x x' rest rest' hlabel heq h ih =>
    intro hcov
    have hx := hcov x (List.mem_cons_self ..)
    rw [heq hx, ih hx fun y hy ↦ hcov y (List.mem_cons_of_mem _ hy)]

theorem PrefixAgree.flatMap {β : Type} (l : List β) {f f' : β → List α}
    (h : ∀ b ∈ l, PrefixAgree label disclosed (f b) (f' b)) :
    PrefixAgree label disclosed (l.flatMap f) (l.flatMap f') := by
  induction l with
  | nil => exact .nil
  | cons b rest ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h b (List.mem_cons_self ..)).append _ _ fun _ ↦
      ih fun b' hb' ↦ h b' (List.mem_cons_of_mem _ hb')

theorem PrefixAgree.map {β : Type} (l : List β) {f f' : β → α}
    (h : ∀ b ∈ l, label (f b) = label (f' b) ∧ (label (f b) ⊆ disclosed → f b = f' b)) :
    PrefixAgree label disclosed (l.map f) (l.map f') := by
  induction l with
  | nil => exact .nil
  | cons b rest ih =>
    rw [List.map_cons, List.map_cons]
    exact .cons _ _ _ _ (h b (List.mem_cons_self ..)).1 (h b (List.mem_cons_self ..)).2 fun _ ↦
      ih fun b' hb' ↦ h b' (List.mem_cons_of_mem _ hb')

end prefixAgree

/-! ## The label of an input -/

/-- **The label of an honest input**: the label of the cell its first ideal port programs. -/
noncomputable abbrev inputLabel (input : HashInput) : Finset CoinName := cellLabel (headBlock input)

theorem cellLabel_headBlock_congr {input input' : HashInput}
    (hfields : cellFields (headBlock input) = cellFields (headBlock input'))
    (hocc : cellOccurrence (headBlock input) = cellOccurrence (headBlock input')) :
    cellLabel (headBlock input) = cellLabel (headBlock input') := by
  ext name
  rw [mem_cellLabel, mem_cellLabel, hfields, hocc]

/-- The payload of a trial has the encoding's honest length. -/
theorem length_trialPayload (L : SeededHashes) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (counter : ℕ) :
    (L.keyMessage lay tree leaf ++ bytesBE 4 (BitVec.ofNat counterBits counter)).length =
      payloadLength (.encoding lay tree leaf) := by
  have h4 : (bytesBE 4 (BitVec.ofNat counterBits counter)).length = 4 := bytesBE_length 4 _
  simp only [List.length_append, SeededHashes.length_keyMessage, h4, payloadLength]

/-- The label of a trial depends on the key and the counter alone. -/
theorem cellLabel_headBlock_trialInput (L L' : SeededHashes) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (counter : ℕ) :
    cellLabel (headBlock (L.trialInput lay tree leaf counter)) =
      cellLabel (headBlock (L'.trialInput lay tree leaf counter)) := by
  unfold SeededHashes.trialInput
  refine cellLabel_headBlock_congr ?_ ?_
  · rw [cellFields_headBlock, cellFields_headBlock]
  · rw [cellOccurrence_headBlock _ _ (length_trialPayload L lay tree leaf counter),
      cellOccurrence_headBlock _ _ (length_trialPayload L' lay tree leaf counter),
      occurrenceOf_encoding _ _ _ _ (SeededHashes.length_keyMessage _ lay tree leaf),
      occurrenceOf_encoding _ _ _ _ (SeededHashes.length_keyMessage _ lay tree leaf)]

/-- The label of a structural slot's input depends on the slot alone. -/
theorem cellLabel_headBlock_slotInput (L L' : SeededHashes) {domain : HashDomain}
    (hd : ∀ lay tree leaf, domain ≠ .encoding lay tree leaf) :
    cellLabel (headBlock (slotInput L.parameter L.valueAt (.hash domain))) =
      cellLabel (headBlock (slotInput L'.parameter L'.valueAt (.hash domain))) := by
  simp only [slotInput]
  refine cellLabel_headBlock_congr ?_ ?_
  · rw [cellFields_headBlock, cellFields_headBlock]
  · rw [cellOccurrence_headBlock_of_ne _ hd, cellOccurrence_headBlock_of_ne _ hd,
      occurrenceOf_tweakableHashInput_ne _ hd, occurrenceOf_tweakableHashInput_ne _ hd]

/-- A slot public at some positions is a structural hash slot. -/
theorem exists_domain_of_mem_public {D : Set ValuePosition} {s : Slot} (hs : s ∈ Public D) :
    ∃ domain, s = .hash domain ∧ ∀ lay tree leaf, domain ≠ .encoding lay tree leaf := by
  cases s with
  | hash domain =>
    refine ⟨domain, rfl, fun lay tree leaf h ↦ ?_⟩
    subst h
    exact hs.1
  | keygen domain => exact hs.1.elim
  | randomizer _ => exact hs.1.elim
  | digest _ _ => exact hs.1.elim

/-- **The own coins of a batch input are in its label.** -/
theorem ownCoins_subset_inputLabel (L : SeededHashes) {D D' : Set ValuePosition}
    {input : HashInput} (hin : input ∈ L.batchInputs D D') :
    ownCoins (slotFields input) (occurrenceOf input) ⊆ inputLabel input := by
  rcases (L.mem_batchInputs_iff D D' input).1 hin with
    ⟨lay, tree, leaf, -, -, -, -, counter, -, rfl⟩ | ⟨s, hs, -, rfl⟩
  · unfold SeededHashes.trialInput
    rw [slotFields_tweakableHashInput]
    exact (ownCoins_subset_slotLabel _ _).trans
      (slotLabel_subset_cellLabel_headBlock _ _ (length_trialPayload L lay tree leaf counter))
  · obtain ⟨domain, rfl, hd⟩ := exists_domain_of_mem_public hs
    simp only [slotInput]
    rw [slotFields_tweakableHashInput]
    exact (ownCoins_subset_slotLabel _ _).trans
      (slotLabel_subset_cellLabel_headBlock _ _ (length_slotPayloadFrom _ hd))

/-! ## The trials of a key in order -/

namespace SeededHashes

variable (L : SeededHashes)

/-- **The trials of a counter search in order**, from `counter` with `attempts` attempts left:
the trial at `counter`, then, unless it encodes the key's message, the trials from the next
counter. -/
def trialList (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) : ℕ → ℕ → List HashInput
  | 0, _ => []
  | attempts + 1, counter =>
    L.trialInput lay tree leaf counter ::
      if (L.encoding lay tree leaf (L.keyMessage lay tree leaf)
          (BitVec.ofNat counterBits counter)).isSome then []
      else trialList lay tree leaf attempts (counter + 1)

theorem range_trialsFrom_map (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    ∀ attempts counter : ℕ,
      (List.range (L.trialsFrom lay tree leaf (L.keyMessage lay tree leaf) attempts counter)).map
          (fun k ↦ L.trialInput lay tree leaf (counter + k)) =
        L.trialList lay tree leaf attempts counter
  | 0, _ => by simp only [trialsFrom, trialList, List.range_zero, List.map_nil]
  | attempts + 1, counter => by
    simp only [trialsFrom, trialList]
    split_ifs with hsome
    · simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero]
    · rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero,
        ← range_trialsFrom_map lay tree leaf attempts (counter + 1)]
      congr 1
      apply List.map_congr_left
      intro k _
      show L.trialInput lay tree leaf (counter + (k + 1)) =
        L.trialInput lay tree leaf (counter + 1 + k)
      rw [Nat.add_assoc, Nat.add_comm 1 k]

/-- **The trials of a key are its trials in order.** -/
theorem keyTrials_eq_trialList (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    L.keyTrials lay tree leaf = L.trialList lay tree leaf encodingAttemptLimit 0 := by
  unfold keyTrials trialCount
  rw [← range_trialsFrom_map]
  simp only [Nat.zero_add]

/-- The signer's answer at a landing is some exactly when every layer is selected. -/
theorem answerSignature_isSome_iff (randomness : Randomness) (index : Index)
    (leaves : FTree → FLeaf) :
    (L.answerSignature randomness index leaves).isSome ↔
      ∀ lay, (L.layerSelect index lay).isSome := by
  unfold answerSignature
  split_ifs with hlayers
  · simp only [Option.isSome_some, true_iff]
    exact fun lay ↦ (L.layerSignature_isSome_iff index lay).1 (hlayers lay)
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact fun h ↦ hlayers fun lay ↦ (L.layerSignature_isSome_iff index lay).2 (h lay)

end SeededHashes

/-! ## The batch of a request -/

section batch

variable (seed : MasterSeed) {coins coins' : Coins} {disclosed : Finset CoinName}
  (hbase : base ⊆ disclosed) (hagree : AgreeOn disclosed coins coins')
include hbase hagree

/-- **The trials of a key agree up to the first uncovered trial.** -/
theorem prefixAgree_trialList (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    ∀ attempts counter : ℕ,
      PrefixAgree inputLabel disclosed
        ((coinSeeded seed coins).trialList lay tree leaf attempts counter)
        ((coinSeeded seed coins').trialList lay tree leaf attempts counter)
  | 0, _ => .nil
  | attempts + 1, counter => by
    simp only [SeededHashes.trialList]
    refine .cons _ _ _ _ (cellLabel_headBlock_trialInput _ _ lay tree leaf counter)
      (fun hcov ↦ ?_) (fun hcov ↦ ?_)
    · exact trialInput_coinSeeded_eq_of_agreeOn seed lay tree leaf counter (hagree.mono hbase)
        (hagree.mono ((payloadCoins_subset_slotLabel _ _).trans
          ((slotLabel_subset_cellLabel_headBlock _ _
            (length_trialPayload (coinSeeded seed coins) lay tree leaf counter)).trans hcov)))
    · have hcoin : coins (trialCoin lay tree leaf counter) =
          coins' (trialCoin lay tree leaf counter) :=
        hagree _ (hcov (trialCoin_mem_cellLabel_headBlock _ lay tree leaf counter))
      rw [encoding_coinSeeded_eq_of_agree seed lay tree leaf
        (SeededHashes.length_keyMessage (coinSeeded seed coins) lay tree leaf)
        (SeededHashes.length_keyMessage (coinSeeded seed coins') lay tree leaf) hcoin]
      split_ifs
      · exact .nil
      · exact prefixAgree_trialList lay tree leaf attempts (counter + 1)

/-- **The trials of a layer agree up to the first uncovered trial**, when the key messages
disclosed are the same. -/
theorem prefixAgree_layerTrials (D D₁ D₂ : Set ValuePosition)
    (hkeys : ∀ lay tree leaf,
      keyMessagePosition lay tree leaf ∈ D₁ ↔ keyMessagePosition lay tree leaf ∈ D₂)
    (lay : Layer) :
    PrefixAgree inputLabel disclosed ((coinSeeded seed coins).layerTrials D D₁ lay)
      ((coinSeeded seed coins').layerTrials D D₂ lay) := by
  unfold SeededHashes.layerTrials
  refine PrefixAgree.flatMap _ _ _ fun tree _ ↦ PrefixAgree.flatMap _ _ _ fun leaf _ ↦ ?_
  by_cases hc : keyMessagePosition lay tree leaf ∈ D₁ ∧ keyMessagePosition lay tree leaf ∉ D
  · rw [ite_eq_left hc, ite_eq_left ⟨(hkeys lay tree leaf).1 hc.1, hc.2⟩,
      SeededHashes.keyTrials_eq_trialList, SeededHashes.keyTrials_eq_trialList]
    exact prefixAgree_trialList seed hbase hagree lay tree leaf _ _
  · rw [ite_eq_right hc, ite_eq_right fun h ↦ hc ⟨(hkeys lay tree leaf).2 h.1, h.2⟩]
    exact .nil

open scoped Classical in
/-- **The inputs of the slots public at `D'` and not at `D` agree up to the first uncovered
one.** -/
theorem prefixAgree_slotInputs (D D' : Set ValuePosition) :
    PrefixAgree inputLabel disclosed
      ((allSlots.filter fun s ↦ s ∈ Public D' ∧ s ∉ Public D).map
        (slotInput (coinSeeded seed coins).parameter (coinSeeded seed coins).valueAt))
      ((allSlots.filter fun s ↦ s ∈ Public D' ∧ s ∉ Public D).map
        (slotInput (coinSeeded seed coins').parameter (coinSeeded seed coins').valueAt)) := by
  refine PrefixAgree.map _ _ _ fun s hs ↦ ?_
  simp only [List.mem_filter, decide_eq_true_eq] at hs
  obtain ⟨domain, rfl, hd⟩ := exists_domain_of_mem_public hs.2.1
  refine ⟨cellLabel_headBlock_slotInput _ _ hd, fun hcov ↦ ?_⟩
  exact slotInput_coinSeeded_eq_of_agreeOn seed domain (hagree.mono hbase)
    (hagree.mono ((payloadCoins_subset_slotLabel _ _).trans
      ((slotLabel_subset_cellLabel_headBlock _ _ (length_slotPayloadFrom _ hd)).trans hcov)))

/-- **A batch agrees up to the first uncovered input**: the trials when the key messages
disclosed are the same, the slots when the positions disclosed are the same once every trial
is covered. -/
theorem prefixAgree_batchInputs (D D₁ D₂ : Set ValuePosition)
    (hkeys : ∀ lay tree leaf,
      keyMessagePosition lay tree leaf ∈ D₁ ↔ keyMessagePosition lay tree leaf ∈ D₂)
    (hslots : (∀ input ∈ (List.finRange numLayers).reverse.flatMap
      ((coinSeeded seed coins).layerTrials D D₁), inputLabel input ⊆ disclosed) → D₁ = D₂) :
    PrefixAgree inputLabel disclosed ((coinSeeded seed coins).batchInputs D D₁)
      ((coinSeeded seed coins').batchInputs D D₂) := by
  unfold SeededHashes.batchInputs
  refine PrefixAgree.append _ _ (PrefixAgree.flatMap _ _ _ fun lay _ ↦
    prefixAgree_layerTrials seed hbase hagree D D₁ D₂ hkeys lay) fun hcov ↦ ?_
  obtain rfl := hslots hcov
  exact prefixAgree_slotInputs seed hbase hagree D D₁

end batch

/-- Membership in a union with a set a position is not in. -/
theorem mem_union_iff_of_not_mem {p : ValuePosition} {A B X : Set ValuePosition} (hX : p ∉ X) :
    p ∈ A ∪ (B ∪ X) ↔ p ∈ A ∪ B := by
  simp only [Set.mem_union, hX, or_false]

/-- A key's message position is not in a conditional landing's positions. -/
theorem keyMessagePosition_not_mem_ite (L : SeededHashes) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (index : Index) (leaves : FTree → FLeaf) (c : Prop) [Decidable c] :
    keyMessagePosition lay tree leaf ∉ (if c then disclosedAt L index leaves else ∅) := by
  split_ifs
  · exact keyMessagePosition_not_mem_disclosedAt L lay tree leaf index leaves
  · exact fun h ↦ h

/-- **The batch of the ideal data** at a transcript, a request and its answer: the inputs public
after the request and not before, with their ideal ports. -/
theorem coinData_batch (π : Equiv.Perm SpongeState) (seed : MasterSeed) (coins : Coins)
    (log : SigningLog Message SigningAnswer) (message : Message) (answer : SigningAnswer) :
    (coinData π seed coins).batch log message answer =
      ((coinSeeded seed coins).batchInputs (disclosedLog (coinSeeded seed coins) log)
        (disclosedLog (coinSeeded seed coins) (log ++ [⟨message, answer⟩]))).flatMap
          (idealPorts π coins) := by
  show batchPortsOf (honestSeeded _) _ _ _ _ = _
  rw [SeededHashes.batchPortsOf_honestSeeded]
  rfl

section request

variable (π : Equiv.Perm SpongeState) (seed : MasterSeed) {coins coins' : Coins}
  {disclosed : Finset CoinName} (hbase : base ⊆ disclosed) (hagree : AgreeOn disclosed coins coins')
  (log : SigningLog Message SigningAnswer)
  (hcov : InputsCovered (coinSeeded seed coins) (disclosedLog (coinSeeded seed coins) log)
    disclosed)
  (message : Message)
include hbase hagree hcov

/-- **The batch inputs of a request under the ideal data agree up to the first uncovered
input**, at coins agreeing on a cover of the transcript's public inputs. -/
theorem prefixAgree_batchInputs_coinData (digest : Option (Randomness × MessageDigest)) :
    PrefixAgree inputLabel disclosed
      ((coinSeeded seed coins).batchInputs (disclosedLog (coinSeeded seed coins) log)
        (disclosedLog (coinSeeded seed coins)
          (log ++ [⟨message, signAnswerOf (coinData π seed coins) digest⟩])))
      ((coinSeeded seed coins').batchInputs (disclosedLog (coinSeeded seed coins') log)
        (disclosedLog (coinSeeded seed coins')
          (log ++ [⟨message, signAnswerOf (coinData π seed coins') digest⟩]))) := by
  have hlog := disclosedLog_coinSeeded_eq_of_covered seed hagree log hcov
  rw [disclosedLog_append_singleton, disclosedLog_append_singleton, ← hlog]
  cases digest with
  | none =>
    simp only [signAnswerOf, disclosedOf, Set.union_empty]
    exact prefixAgree_batchInputs seed hbase hagree _ _ _ (fun _ _ _ ↦ Iff.rfl) fun _ ↦ rfl
  | some digest =>
    rw [signAnswerOf_coinData, signAnswerOf_coinData]
    simp only [disclosedOf]
    refine prefixAgree_batchInputs seed hbase hagree _ _ _ (fun lay tree leaf ↦ ?_) fun htrials ↦ ?_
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
          · exact agreeOn_trialCoins_of_covered seed hcov hagree lay htree hkept hD _
              (trialCoin_mem_trialCoins _ _ _ _ hc)
          · refine hagree _ (htrials _ ?_
              (trialCoin_mem_cellLabel_headBlock (coinSeeded seed coins) lay _ _ counter))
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

/-- **Once the whole batch of a request is covered, the ideal data's answer is the same under
the two coins.** -/
theorem signAnswerOf_coinData_eq_of_batch_covered (digest : Option (Randomness × MessageDigest))
    (hbatch : ∀ input ∈ (coinSeeded seed coins).batchInputs
      (disclosedLog (coinSeeded seed coins) log)
      (disclosedLog (coinSeeded seed coins)
        (log ++ [⟨message, signAnswerOf (coinData π seed coins) digest⟩])),
      inputLabel input ⊆ disclosed) :
    signAnswerOf (coinData π seed coins) digest = signAnswerOf (coinData π seed coins') digest := by
  cases digest with
  | none => simp only [signAnswerOf]
  | some digest =>
    have hcov' := inputsCovered_of_batch (coinSeeded seed coins)
      (disclosedLog_subset_append _ _ _) hcov hbatch
    refine signAnswerOf_coinData_eq_of_covered seed π hagree digest ?_ hcov'
    rw [disclosedLog_append_singleton]
    exact Set.subset_union_right

end request

end leanSphincs.Quantum
