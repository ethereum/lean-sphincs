module

public import Quantum.DisclosureStructure

@[expose] public section

/-!
# The digests a head block carries

Slice S3 of `quantum-security/qrpm-design.md` (§3.4), towards the payload-keyed head cells.
The head block of a tweakable hash input is `P ‖ ADRS ‖ payload`, cut at the rate: it carries
the parameter, the address and the first `rate - hashBytes - 22 = 96` payload bytes, whole
digests `0` to `4` of the payload (`headDigest`). This file proves

* **the head block holds its input's first bits** (`headBlock_apply`) and **payload digest `i`
  of a tweakable hash input is read off its head block** (`headDigest_tweakableHashInput`);
* **the first payload position of a structural slot** (`firstPayload`: the previous chain
  position, the end of chain `0`, the left child or the spine child, the FORS secret, the left
  FORS child, the root of FORS tree `0`) **and the second of a binary one** (`secondPayload`:
  the right child or the surrogate, the right FORS child) **are the digests `0` and `1` of the
  slot's honest input** (`headDigest_slotInput_zero`, `headDigest_slotInput_one`), **the key
  message of a trial its digest `0`** (`headDigest_trialInput`); both are in range
  (`firstPayload_inRange`, `secondPayload_inRange`, `keyMessagePosition_inRange`);
* **a slot whose payload is not computable has its first or second payload position not
  computable** (`not_known_firstPayload_or_secondPayload`), by the disclosure structure
  (`Quantum/DisclosureStructure.lean`) for the one-time leaves and the FORS roots compressions.

Status: no security theorem is proved here.
-/

open Finset
open leanSphincs.Concrete (leafOfNat childTree rootTree leafPayload nodePayload rootsPayload
  rootPayload)
open leanSphincs.Keccak (padFirst padBlock rate)

namespace leanSphincs.Quantum

open SufCma

variable [Params]

/-! ## The head block holds its input's first bits -/

omit [Params] in
/-- **The head block holds the input's first `rateBits` bits.** -/
theorem headBlock_apply (input : HashInput) (j : Fin rateBits) (hj : j.val < 8 * input.length) :
    headBlock input j = inputBit input j.val := by
  unfold headBlock
  split_ifs with hshort
  · rw [blockBits_apply, padBlock_eq_append padFirst input hshort, inputBit_append_left _ _ _ hj]
  · have hrate : rate = 136 := rfl
    have hbits : j.val < 1088 := j.isLt
    rw [blockBits_apply, inputBit_take _ _ _ (by omega)]

/-! ## The digests of a head block -/

/-- **The byte offset of payload digest `i`** of a tweakable hash input: after the parameter
and the address. -/
def payloadOffset (i : ℕ) : ℕ := hashBytes + 22 + hashBytes * i

theorem payloadOffset_eq (i : ℕ) : payloadOffset i = 40 + 18 * i := by
  rw [payloadOffset, hashBytes_eq]

theorem payloadOffset_lt {i : ℕ} (hi : i < 5) (j : Fin digestBits) :
    8 * payloadOffset i + j.val < rateBits := by
  have hj : j.val < 144 := lt_of_lt_of_eq j.isLt digestBits_eq
  rw [rateBits_eq, payloadOffset_eq]
  omega

/-- **Payload digest `i` of a head block**, `i < 5`: the `digestBits` bits at the offset. -/
def headDigest (block : RateBits) (i : ℕ) (hi : i < 5) : Digest :=
  ofBits fun j : Fin digestBits ↦ block ⟨8 * payloadOffset i + j.val, payloadOffset_lt hi j⟩

theorem getLsbD_headDigest (block : RateBits) {i : ℕ} (hi : i < 5) (k : ℕ) (hk : k < digestBits) :
    (headDigest block i hi).getLsbD k =
      decide (block ⟨8 * payloadOffset i + k, payloadOffset_lt hi ⟨k, hk⟩⟩ = 1) :=
  getLsbD_ofBits _ k hk

omit [Params] in
theorem decide_bitOf_eq_one (bit : Bool) : decide (bitOf bit = 1) = bit := by
  cases bit <;> decide

/-- **Payload digest `i` of a tweakable hash input is read off its head block**: the digest
after `hashBytes · i` payload bytes. -/
theorem headDigest_tweakableHashInput (parameter : PublicParameter) (domain : HashDomain)
    (before : HashInput) (digest : Digest) (rest : HashInput) {i : ℕ} (hi : i < 5)
    (hbefore : before.length = hashBytes * i) :
    headDigest (headBlock (tweakableHashInput parameter domain
      (before ++ bytesLE hashBytes digest ++ rest))) i hi = digest := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have h18 := hashBytes_eq
  have hoff := payloadOffset_eq i
  have hk' : k < 8 * hashBytes := hk
  have hk144 : k < 144 := lt_of_lt_of_eq hk digestBits_eq
  have hhead : (bytesLE hashBytes parameter ++ tweakBytes domain).length = 40 := by
    rw [List.length_append, length_bytesLE_parameter, tweakBytes, fieldBytes_length, h18]
  have hmid : (before ++ bytesLE hashBytes digest).length = 18 * (i + 1) := by
    rw [List.length_append, hbefore, length_bytesLE_digest, h18]
    ring
  have hbefore' : before.length = 18 * i := by rw [hbefore, h18]
  have hlen : 8 * payloadOffset i + k <
      8 * (tweakableHashInput parameter domain
        (before ++ bytesLE hashBytes digest ++ rest)).length := by
    rw [tweakableHashInput, List.length_append, hhead, List.length_append, hmid]
    omega
  rw [getLsbD_headDigest _ hi k hk, headBlock_apply _ _ hlen]
  dsimp only
  rw [tweakableHashInput,
    inputBit_append_right (bytesLE hashBytes parameter ++ tweakBytes domain) _
      (8 * payloadOffset i + k) (by rw [hhead]; omega),
    hhead, inputBit_append_left (before ++ bytesLE hashBytes digest) _ _ (by rw [hmid]; omega),
    inputBit_append_right before _ _ (by rw [hbefore']; omega), hbefore',
    show 8 * payloadOffset i + k - 8 * 40 - 8 * (18 * i) = k by omega,
    inputBit_bytesLE hashBytes digest k hk', decide_bitOf_eq_one]
  rfl

/-- The first digest of a digest vector. -/
theorem flatMap_ofFn_eq_cons {n : ℕ} (h : 0 < n) (g : Fin n → Digest) :
    (List.ofFn g).flatMap (bytesLE hashBytes) =
      bytesLE hashBytes (g ⟨0, h⟩) ++
        (List.ofFn fun i : Fin (n - 1) ↦ g ⟨i.val + 1, by have := i.isLt; omega⟩).flatMap
          (bytesLE hashBytes) := by
  cases n with
  | zero => exact absurd h (lt_irrefl 0)
  | succ m =>
    simp only [List.ofFn_succ]
    rfl

/-- **A leaf payload starts with the end of chain `0`.** -/
theorem leafPayload_eq_cons (endpoints : ChainIndex → Digest) :
    leafPayload endpoints = bytesLE hashBytes (endpoints ⟨0, numChains_pos⟩) ++
      (List.ofFn fun i : Fin (numChains - 1) ↦
        endpoints ⟨i.val + 1, by have := i.isLt; omega⟩).flatMap (bytesLE hashBytes) :=
  flatMap_ofFn_eq_cons numChains_pos endpoints

/-- **A roots payload starts with the root of FORS tree `0`.** -/
theorem rootsPayload_eq_cons (roots : FTree → Digest) :
    rootsPayload roots = bytesLE hashBytes (roots ⟨0, Params.forsTrees_pos⟩) ++
      (List.ofFn fun i : Fin (forsTrees - 1) ↦
        roots ⟨i.val + 1, by have := i.isLt; omega⟩).flatMap (bytesLE hashBytes) :=
  flatMap_ofFn_eq_cons Params.forsTrees_pos roots

/-! ## The first and second payload positions -/

/-- **The first payload position of a domain**: the position whose digest is the first of its
payload (the key message of an encoding). -/
def firstPayload : HashDomain → ValuePosition
  | .chain lay tree leaf chain step => chainPosition lay tree leaf chain step.val
  | .leaf lay tree leaf => chainPosition lay tree leaf ⟨0, numChains_pos⟩ (chainLength - 1)
  | .node lay tree level nodeIdx =>
    if level ≤ keptHeight lay then treePosition lay tree (level - 1) (2 * nodeIdx)
    else treePosition lay tree (level - 1) 0
  | .encoding lay tree leaf => keyMessagePosition lay tree leaf
  | .forsLeaf index κ leaf => .forsSecret index κ leaf
  | .forsNode index κ level node => forsPosition index κ level.val (2 * node.val)
  | .forsRoots index => forsPosition index ⟨0, Params.forsTrees_pos⟩ forsHeight 0

/-- **The second payload position of a domain**: the position whose digest is the second of
the payload of a node compression (the right child, the surrogate of a spine node, the right
FORS child); the first position for the other domains. -/
def secondPayload : HashDomain → ValuePosition
  | .node lay tree level nodeIdx =>
    if level ≤ keptHeight lay then treePosition lay tree (level - 1) (2 * nodeIdx + 1)
    else surrogatePosition (level - 1)
  | .forsNode index κ level node => forsPosition index κ level.val (2 * node.val + 1)
  | domain => firstPayload domain

/-- A domain whose honest payload holds two digests. -/
def Binary : HashDomain → Prop
  | .node .. => True
  | .forsNode .. => True
  | _ => False

/-- **The first payload position's digest is digest `0` of the slot's honest input.** -/
theorem headDigest_slotInput_zero (parameter : PublicParameter) (f : ValuePosition → Digest)
    {domain : HashDomain} (hd : ∀ lay tree leaf, domain ≠ .encoding lay tree leaf) :
    headDigest (headBlock (slotInput parameter f (.hash domain))) 0 (by omega) =
      f (firstPayload domain) := by
  cases domain with
  | chain lay tree leaf chain step =>
    simpa only [slotInput, slotPayloadFrom, firstPayload, List.nil_append, List.append_nil] using
      headDigest_tweakableHashInput parameter (.chain lay tree leaf chain step) []
        (f (chainPosition lay tree leaf chain step.val)) [] (by omega) rfl
  | leaf lay tree leaf =>
    simp only [slotInput, slotPayloadFrom, firstPayload, leafPayload_eq_cons]
    simpa only [List.nil_append] using headDigest_tweakableHashInput parameter (.leaf lay tree leaf)
      [] (f (chainPosition lay tree leaf ⟨0, numChains_pos⟩ (chainLength - 1))) _ (by omega) rfl
  | node lay tree level nodeIdx =>
    simp only [slotInput, slotPayloadFrom, firstPayload, nodePayload]
    split_ifs
    · simpa only [List.nil_append] using headDigest_tweakableHashInput parameter
        (.node lay tree level nodeIdx) [] (f (treePosition lay tree (level - 1) (2 * nodeIdx)))
        (bytesLE hashBytes (f (treePosition lay tree (level - 1) (2 * nodeIdx + 1)))) (by omega) rfl
    · simpa only [List.nil_append] using headDigest_tweakableHashInput parameter
        (.node lay tree level nodeIdx) [] (f (treePosition lay tree (level - 1) 0))
        (bytesLE hashBytes (f (surrogatePosition (level - 1)))) (by omega) rfl
  | encoding lay tree leaf => exact absurd rfl (hd lay tree leaf)
  | forsLeaf index κ leaf =>
    simpa only [slotInput, slotPayloadFrom, firstPayload, List.nil_append, List.append_nil] using
      headDigest_tweakableHashInput parameter (.forsLeaf index κ leaf) []
        (f (.forsSecret index κ leaf)) [] (by omega) rfl
  | forsNode index κ level node =>
    simpa only [slotInput, slotPayloadFrom, firstPayload, nodePayload, List.nil_append] using
      headDigest_tweakableHashInput parameter (.forsNode index κ level node) []
        (f (forsPosition index κ level.val (2 * node.val)))
        (bytesLE hashBytes (f (forsPosition index κ level.val (2 * node.val + 1)))) (by omega) rfl
  | forsRoots index =>
    simp only [slotInput, slotPayloadFrom, firstPayload, rootsPayload_eq_cons]
    simpa only [List.nil_append] using headDigest_tweakableHashInput parameter (.forsRoots index)
      [] (f (forsPosition index ⟨0, Params.forsTrees_pos⟩ forsHeight 0)) _ (by omega) rfl

/-- **The second payload position's digest is digest `1` of a binary slot's honest input.** -/
theorem headDigest_slotInput_one (parameter : PublicParameter) (f : ValuePosition → Digest)
    {domain : HashDomain} (hd : Binary domain) :
    headDigest (headBlock (slotInput parameter f (.hash domain))) 1 (by omega) =
      f (secondPayload domain) := by
  cases domain with
  | node lay tree level nodeIdx =>
    simp only [slotInput, slotPayloadFrom, secondPayload, nodePayload]
    split_ifs
    · simpa only [List.append_nil] using headDigest_tweakableHashInput parameter
        (.node lay tree level nodeIdx)
        (bytesLE hashBytes (f (treePosition lay tree (level - 1) (2 * nodeIdx))))
        (f (treePosition lay tree (level - 1) (2 * nodeIdx + 1))) [] (by omega)
        (by rw [length_bytesLE_digest, Nat.mul_one])
    · simpa only [List.append_nil] using headDigest_tweakableHashInput parameter
        (.node lay tree level nodeIdx)
        (bytesLE hashBytes (f (treePosition lay tree (level - 1) 0)))
        (f (surrogatePosition (level - 1))) [] (by omega)
        (by rw [length_bytesLE_digest, Nat.mul_one])
  | forsNode index κ level node =>
    simpa only [slotInput, slotPayloadFrom, secondPayload, nodePayload, List.append_nil] using
      headDigest_tweakableHashInput parameter (.forsNode index κ level node)
        (bytesLE hashBytes (f (forsPosition index κ level.val (2 * node.val))))
        (f (forsPosition index κ level.val (2 * node.val + 1))) [] (by omega)
        (by rw [length_bytesLE_digest, Nat.mul_one])
  | chain => exact hd.elim
  | leaf => exact hd.elim
  | encoding => exact hd.elim
  | forsLeaf => exact hd.elim
  | forsRoots => exact hd.elim

/-! ## The key message -/

namespace SeededHashes

variable (L : SeededHashes)

/-- **The value at a key's message position is the root it signs.** -/
theorem valueAt_keyMessagePosition (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    L.valueAt (keyMessagePosition lay tree leaf) =
      if hbelow : lay.val + 1 < numLayers then
        L.treeRoot ⟨lay.val + 1, hbelow⟩ (childTree lay tree leaf)
      else L.forsKey (childTree lay tree leaf) := by
  unfold keyMessagePosition
  split_ifs with hbelow
  · have hle := layerHeight_le ⟨lay.val + 1, hbelow⟩
    have hkept := Completeness.keptHeight_le ⟨lay.val + 1, hbelow⟩
    simp only [treePosition, valueAt, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hle), leafOfNat,
      Nat.zero_mod, treeRoot]
    split_ifs with h
    · have heq : keptHeight ⟨lay.val + 1, hbelow⟩ = layerHeight ⟨lay.val + 1, hbelow⟩ :=
        le_antisymm hkept h
      rw [heq, Nat.sub_self]
      rfl
    · rfl
  · rfl

/-- **The key message is the root payload of the value at the message position.** -/
theorem keyMessage_eq_rootPayload (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    L.keyMessage lay tree leaf = rootPayload (L.valueAt (keyMessagePosition lay tree leaf)) := by
  rw [valueAt_keyMessagePosition]
  unfold keyMessage
  split_ifs <;> rfl

/-- **The key message of a trial is digest `0` of its head block.** -/
theorem headDigest_trialInput (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (counter : ℕ) :
    headDigest (headBlock (L.trialInput lay tree leaf counter)) 0 (by omega) =
      L.valueAt (keyMessagePosition lay tree leaf) := by
  unfold trialInput
  rw [keyMessage_eq_rootPayload]
  simpa only [rootPayload, List.nil_append] using headDigest_tweakableHashInput L.parameter
    (.encoding lay tree leaf) [] (L.valueAt (keyMessagePosition lay tree leaf))
    (bytesBE 4 (BitVec.ofNat counterBits counter)) (by omega) rfl

end SeededHashes

/-! ## The range -/

theorem keyMessagePosition_inRange (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    PositionInRange (keyMessagePosition lay tree leaf) := by
  unfold keyMessagePosition
  split_ifs
  · exact Or.inr (Nat.zero_mod _)
  · trivial

theorem treePosition_inRange_of_le (lay : Layer) (tree : TreeIndex) {level : ℕ}
    (hlevel : level ≤ keptHeight lay) (node : ℕ) :
    PositionInRange (treePosition lay tree level node) :=
  Or.inl (le_trans (Nat.mod_le _ _) hlevel)

theorem treePosition_inRange_zero (lay : Layer) (tree : TreeIndex) (level : ℕ) :
    PositionInRange (treePosition lay tree level 0) :=
  Or.inr (Nat.zero_mod _)

theorem forsPosition_inRange (index : Index) (κ : FTree) {height node : ℕ}
    (hheight : height ≤ forsHeight) (hnode : node < 2 ^ (forsHeight - height)) :
    PositionInRange (forsPosition index κ height node) := by
  show node % 2 ^ forsHeight < 2 ^ (forsHeight - height % (forsHeight + 1))
  rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hheight),
    Nat.mod_eq_of_lt (hnode.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))]
  exact hnode

/-- **The first payload position of a slot of the table is in range.** -/
theorem firstPayload_inRange {domain : HashDomain} (hs : InTable (.hash domain)) :
    PositionInRange (firstPayload domain) := by
  cases domain with
  | chain => trivial
  | leaf => trivial
  | node lay tree level nodeIdx =>
    simp only [firstPayload]
    split_ifs with hlevel
    · exact treePosition_inRange_of_le lay tree (by omega) _
    · exact treePosition_inRange_zero lay tree _
  | encoding => exact hs.elim
  | forsLeaf => trivial
  | forsNode index κ level node =>
    obtain ⟨-, hnode⟩ := hs
    have hlt := level.isLt
    refine forsPosition_inRange index κ (by omega) ?_
    have : 2 ^ (forsHeight - level.val) = 2 * 2 ^ (forsHeight - (level.val + 1)) := by
      rw [← Nat.pow_succ']
      congr 1
      omega
    omega
  | forsRoots index =>
    exact forsPosition_inRange index _ le_rfl (by rw [Nat.sub_self]; exact Nat.one_pos)

/-- **The second payload position of a slot of the table is in range.** -/
theorem secondPayload_inRange {domain : HashDomain} (hs : InTable (.hash domain)) :
    PositionInRange (secondPayload domain) := by
  cases domain with
  | node lay tree level nodeIdx =>
    obtain ⟨-, -, hlayer, -, -⟩ := hs
    simp only [secondPayload]
    split_ifs with hlevel
    · exact treePosition_inRange_of_le lay tree (by omega) _
    · have htop : lay = topLayer := by
        by_contra hne
        have := Completeness.keptHeight_of_ne_top lay (fun h ↦ hne (Fin.ext h))
        omega
      subst htop
      have hmax := layerHeight_le topLayer
      refine ⟨by omega, ?_⟩
      show keptHeight topLayer ≤ (level - 1) % maxLayerHeight
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  | forsNode index κ level node =>
    obtain ⟨-, hnode⟩ := hs
    have hlt := level.isLt
    refine forsPosition_inRange index κ (by omega) ?_
    have : 2 ^ (forsHeight - level.val) = 2 * 2 ^ (forsHeight - (level.val + 1)) := by
      rw [← Nat.pow_succ']
      congr 1
      omega
    omega
  | chain => exact firstPayload_inRange hs
  | leaf => exact firstPayload_inRange hs
  | encoding => exact hs.elim
  | forsLeaf => exact firstPayload_inRange hs
  | forsRoots => exact firstPayload_inRange hs

/-! ## A slot that is not public has a payload position not computable -/

/-- **A slot of the table whose payload is not computable has its first payload position not
computable, or is binary and has its second not computable.** -/
theorem not_known_firstPayload_or_secondPayload (L : SeededHashes)
    (log : SigningLog Message SigningAnswer) {domain : HashDomain} (hs : InTable (.hash domain))
    (hnot : ¬ PayloadIn (Known (disclosedLog L log)) (.hash domain)) :
    ¬ Known (disclosedLog L log) (firstPayload domain) ∨
      Binary domain ∧ ¬ Known (disclosedLog L log) (secondPayload domain) := by
  cases domain with
  | chain lay tree leaf chain step => exact Or.inl hnot
  | leaf lay tree leaf => exact Or.inl (not_known_chainEnd_zero L log hs hnot)
  | node lay tree level nodeIdx =>
    simp only [PayloadIn, firstPayload, secondPayload] at hnot ⊢
    split_ifs at hnot ⊢ <;> exact (not_and_or.1 hnot).imp id (fun h ↦ ⟨trivial, h⟩)
  | encoding => exact hs.elim
  | forsLeaf index κ leaf => exact Or.inl hnot
  | forsNode index κ level node =>
    exact (not_and_or.1 hnot).imp id (fun h ↦ ⟨trivial, h⟩)
  | forsRoots index => exact Or.inl (not_known_forsRoot_zero L log hs hnot)

end leanSphincs.Quantum

end
