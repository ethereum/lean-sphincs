module

public import Proof.V2.Front.H5.Tickets

@[expose] public section

/-!
# H5, the case analysis of a won run (P1A Theorem 5.1 with Errata 2 and 5; REVIEW-H5 §1)

Fix a sample `ω` without counter failure and a won state `s` with its forgery `F` and log (`WinWitness`), and
assume that no ghost on the path to `s` is bad (`PathGood s`). Following the verifier down from the root:

- **§1.1, unlanded index** (`case_unlanded`, P1A Theorem 5.1, step 1): the forgery's index is landed: otherwise
  the top tree's fold crosses a boundary node whose surrogate is a target of every input.
- **§1.1, tree folds** (`case_tree`, step 1): at each layer, a fold reaching the canonical root starts from the
  canonical WOTS+C public key, since the highest non-canonical input reaching a label is a structural hit.
- **§1.1, WOTS+C public keys** (`case_wotsLeaf`, step 1): a canonical public key is reached from canonical
  chain ends.
- **§1.2, chains** (`case_chains`, step 2): canonical chain ends from the forged word `w` give
  `(x − w)^+ ≤ D_ℓ`, and a forged value at `w_i ≥ x_i` is canonical (contacts, hits, tickets, the held-cell hit).
- **§1.3, encoding** (`case_encoding`, step 3): `(x − w)^+ ≤ D_ℓ` forces the honest message and counter (`δ = 0`
  is bad, a unit deficit at `D_ℓ = e_i` is bad or `Compatible`).
- **§1.4, FORS** (`case_fors`, step 5): with a canonical FORS key, every leaf of the forged view is available at
  the end (flags, held labels, openings).
- **§1.5, the digest** (`case_digest`, step 6): the forgery's digest is a pending element without its shield,
  or the forgery reuses a signed message with its selected randomizer (the signer is the scan).
- **§1.5, SUF** (`case_suf`, step 6): in the latter case every verifier input is canonical, so the forgery is
  the logged signature.

The free classes (REVIEW-H5 §1.6) are used inside these cases. `layer_down` and `layers_canonical` (P1A
Theorem 5.1, step 4) assemble §1.1–§1.3 down the layers.
-/

open ENNReal OracleComp OracleSpec

namespace leanSphincs.V2

variable [Params]

open Security Security.HiddenGraph Security.HiddenBridge Concrete

attribute [local instance] Classical.propDecidable

namespace H5

/-! ## The verifier's values -/

/-- The FORS key the verifier recovers. -/
noncomputable def vFors (ω : Sample) (F : SignedMessage) : ForsKey :=
  verificationFors (impl ω) ω.virt.pk F.message F.signature

/-- The root the verifier folds at the layer `k` above the bottom. -/
noncomputable def vFold (ω : Sample) (F : SignedMessage) (k : ℕ) : Digest :=
  walkFold (impl ω) ω.virt.parameter (vIndex ω F) F.signature (vFors ω F) k

/-- The WOTS+C public key the verifier recovers at the layer `k` above the bottom. -/
noncomputable def vLeaf (ω : Sample) (F : SignedMessage) (k : ℕ) : Option Digest :=
  layerLeaf (impl ω) ω.virt.parameter (vIndex ω F) F.signature (layerUp k) (vMessage ω F k)

/-- The key of the layer `k` above the bottom on the forgery's path. -/
noncomputable def vKey (ω : Sample) (F : SignedMessage) (k : ℕ) : Key := keyAt (vIndex ω F) (layerUp k)

/-- The forged layer signature at the layer `k` above the bottom. -/
def vPart (F : SignedMessage) (k : ℕ) : LayerSignature (layerUp k) := F.signature.layers (layerUp k)

/-- The canonical WOTS+C public key (leaf label) of a key. -/
noncomputable def leafLabel (ω : Sample) (ℓ : Key) : Digest := truncateHash (labels ω (.leaf ℓ.1 ℓ.2.1 ℓ.2.2))

/-- The word that a key's encoding trial on `msg` and `ctr` decodes to at the sample. -/
noncomputable def fword (ω : Sample) (ℓ : Key) (msg : HashInput) (ctr : Counter) : Option Encoding :=
  TargetSum.decodeOutput (ω.answerFn (Completeness.encodeInput ω.virt.parameter ℓ.1 ℓ.2.1 ℓ.2.2 msg ctr.toNat))

/-- The chain end the verifier recovers on chain `i` of a key from the digit `w` and the value `val`. -/
noncomputable def chainEnd (ω : Sample) (ℓ : Key) (i : ChainIndex) (w : Digit) (val : Digest) : Digest :=
  evalWithAnswerFn (impl ω) (recoverChain ω.virt.parameter ℓ.1 ℓ.2.1 ℓ.2.2 i w val : OracleComp HashSpec Digest)

/-- The canonical top of chain `i` of a key: the sample's coordinate at position `w − 1`. -/
def topValue (ω : Sample) (ℓ : Key) (i : ChainIndex) : Digest :=
  ω.table (.chain ℓ.1 ℓ.2.1 ℓ.2.2 i ⟨chainLength - 1, Nat.sub_lt (Nat.two_pow_pos winternitzBits) Nat.one_pos⟩)

/-- The forgery reuses a signed message with the randomizer its signature selected (the SUF case, P1A
Theorem 5.1, step 6). -/
def SufCase (s : World) (F : SignedMessage) : Prop :=
  ∃ R0 σl, (⟨.sign F.message, (R0, some σl)⟩ : Entry) ∈ s.hist ∧ σl.randomness = F.signature.randomness

/-! ## The cases -/

/-- **§1.1, unlanded index** (P1A Theorem 5.1, step 1; `exists_boundary_level`, `target_boundary`): a won run
on a good path has a landed index. -/
theorem case_unlanded (ω : Sample) (ht : TableOk ω) (hω : ¬ ω.virt.Bad₀) (s : World) (F : SignedMessage)
    (log : QueryLog SigningSpec) (W : WinWitness ω s F log) (hg : PathGood s) : Landed (vIndex ω F) := by
  sorry

/-- **§1.1, a tree fold** (P1A Theorem 5.1, step 1; `target_of_noncanonical`): a fold of layer `k` reaching the
canonical root of its tree starts from the canonical WOTS+C public key. -/
theorem case_tree (ω : Sample) (ht : TableOk ω) (s : World) (F : SignedMessage) (log : QueryLog SigningSpec)
    (W : WinWitness ω s F log) (hg : PathGood s) (hl : Landed (vIndex ω F)) (k : ℕ) (hk : k < numLayers)
    (hroot : vFold ω F k = ω.data.treeRoot (layerUp k) (treeIndexAt (vIndex ω F) (layerUp k))) :
    vLeaf ω F k = some (leafLabel ω (vKey ω F k)) := by
  sorry

/-- **§1.1, a WOTS+C public key** (P1A Theorem 5.1, step 1): a canonical public key is recovered from a decoded
word and canonical chain ends. -/
theorem case_wotsLeaf (ω : Sample) (ht : TableOk ω) (s : World) (F : SignedMessage) (log : QueryLog SigningSpec)
    (W : WinWitness ω s F log) (hg : PathGood s) (hl : Landed (vIndex ω F)) (k : ℕ) (hk : k < numLayers)
    (hleaf : vLeaf ω F k = some (leafLabel ω (vKey ω F k))) :
    ∃ w, fword ω (vKey ω F k) (vMessage ω F k) (vPart F k).counter = some w ∧
      ∀ i, chainEnd ω (vKey ω F k) i (w i) ((vPart F k).chainValues i) = topValue ω (vKey ω F k) i := by
  sorry

/-- **§1.2, chains** (P1A Theorem 5.1, step 2; L3.3, L3.4; the ticket rule and the held-cell hit): canonical
chain ends from the forged word `w` give `(x − w)^+ ≤ D_ℓ`, and the forged value of a chain with `w_i ≥ x_i` is
the canonical one. -/
theorem case_chains (ω : Sample) (ht : TableOk ω) (hω : ¬ ω.virt.Bad₀) (s : World) (F : SignedMessage)
    (log : QueryLog SigningSpec) (W : WinWitness ω s F log) (hg : PathGood s) (hl : Landed (vIndex ω F))
    (k : ℕ) (hk : k < numLayers) (w : Encoding)
    (hw : fword ω (vKey ω F k) (vMessage ω F k) (vPart F k).counter = some w)
    (hend : ∀ i, chainEnd ω (vKey ω F k) i (w i) ((vPart F k).chainValues i) = topValue ω (vKey ω F k) i)
    (x : Encoding) (hx : ω.virt.word (vKey ω F k) = some x) :
    ∀ i, (x i).val ≤ (w i).val + (if s.ghost.depth (vKey ω F k) = some i then 1 else 0) ∧
      ((x i).val ≤ (w i).val →
        (vPart F k).chainValues i = ω.table (.chain (vKey ω F k).1 (vKey ω F k).2.1 (vKey ω F k).2.2 i (w i))) := by
  sorry

/-- **§1.3, encoding** (P1A Theorem 5.1, step 3; L3.5′; `encodingNext`): a forged word within the depth of the
key comes from the key's honest message and prepared counter. -/
theorem case_encoding (ω : Sample) (ht : TableOk ω) (hω : ¬ ω.virt.Bad₀) (s : World) (F : SignedMessage)
    (log : QueryLog SigningSpec) (W : WinWitness ω s F log) (hg : PathGood s) (hl : Landed (vIndex ω F))
    (k : ℕ) (hk : k < numLayers) (w : Encoding)
    (hw : fword ω (vKey ω F k) (vMessage ω F k) (vPart F k).counter = some w)
    (x : Encoding) (hx : ω.virt.word (vKey ω F k) = some x)
    (hdef : ∀ i, (x i).val ≤ (w i).val + (if s.ghost.depth (vKey ω F k) = some i then 1 else 0)) :
    w = x ∧ vMessage ω F k = keyMessages ω.data (vKey ω F k) ∧
      ω.virt.prepared (vKey ω F k) = some ((vPart F k).counter, x) := by
  sorry

/-- **§1.4, FORS** (P1A Theorem 5.1, step 5, Erratum 5; `ghostHash`'s leaf and pair branches): when the verifier
signs the canonical FORS key at the bottom, every leaf of the forged view is available in the final ghost. -/
theorem case_fors (ω : Sample) (ht : TableOk ω) (s : World) (F : SignedMessage) (log : QueryLog SigningSpec)
    (W : WinWitness ω s F log) (hg : PathGood s) (hl : Landed (vIndex ω F))
    (h0 : vMessage ω F 0 = keyMessages ω.data (vKey ω F 0)) (κ : FTree) :
    digestLeaves (vDigest ω F) κ ∈ s.ghost.availIn s.ghost.views (instOf (vIndex ω F) hl) κ := by
  sorry

/-- **§1.5, the digest** (P1A Theorem 5.1, step 6, Erratum 1; `signAt_eq_scan`, `assembled_isSome`): the
forgery's landed digest is a pending element whose shield is absent, unless the forgery reuses a signed message
with its selected randomizer. -/
theorem case_digest (ω : Sample) (ht : TableOk ω) (hω : ¬ ω.virt.Bad₀) (s : World) (F : SignedMessage)
    (log : QueryLog SigningSpec) (W : WinWitness ω s F log) (hg : PathGood s) (hl : Landed (vIndex ω F)) :
    SufCase s F ∨ ∃ e ∈ s.ghost.pending, e.view = (instOf (vIndex ω F) hl, digestLeaves (vDigest ω F)) ∧
      s.ghost.viewsFor e = s.ghost.views := by
  sorry

/-- **§1.5, SUF** (P1A Theorem 5.1, step 6; `signAt_eq_scan`): a forgery on a signed message with its selected
randomizer, all of whose verifier inputs are canonical on a good path, is the logged signature. -/
theorem case_suf (ω : Sample) (ht : TableOk ω) (hω : ¬ ω.virt.Bad₀) (s : World) (F : SignedMessage)
    (log : QueryLog SigningSpec) (W : WinWitness ω s F log) (hg : PathGood s) (hl : Landed (vIndex ω F))
    (hmsg : ∀ k < numLayers, vMessage ω F k = keyMessages ω.data (vKey ω F k))
    {R0 : Randomness} {σl : Signature} (hmem : (⟨.sign F.message, (R0, some σl)⟩ : Entry) ∈ s.hist)
    (hR : σl.randomness = F.signature.randomness) : F.signature = σl := by
  sorry

/-! ## Down the layers (P1A Theorem 5.1, step 4) -/

/-- **One layer** (§1.1–§1.3): a fold of layer `k` reaching the canonical root of its tree signs the key's
honest message. -/
theorem layer_down (ω : Sample) (ht : TableOk ω) (hω : ¬ ω.virt.Bad₀) (s : World) (F : SignedMessage)
    (log : QueryLog SigningSpec) (W : WinWitness ω s F log) (hg : PathGood s) (hl : Landed (vIndex ω F))
    (k : ℕ) (hk : k < numLayers)
    (hroot : vFold ω F k = ω.data.treeRoot (layerUp k) (treeIndexAt (vIndex ω F) (layerUp k))) :
    vMessage ω F k = keyMessages ω.data (vKey ω F k) := by
  have hleaf := case_tree ω ht s F log W hg hl k hk hroot
  obtain ⟨w, hw, hend⟩ := case_wotsLeaf ω ht s F log W hg hl k hk hleaf
  obtain ⟨x, hx⟩ : ∃ x, ω.virt.word (vKey ω F k) = some x := by
    cases hp : ω.virt.prepared (vKey ω F k) with
    | none => exact absurd ⟨vIndex ω F, layerUp k, hp⟩ hω
    | some r => exact ⟨r.2, by simp [Virt.word, hp]⟩
  have hc := case_chains ω ht hω s F log W hg hl k hk w hw hend x hx
  exact (case_encoding ω ht hω s F log W hg hl k hk w hw x hx fun i => (hc i).1).2.1

/-- **Down the layers** (P1A Theorem 5.1, step 4; `verified_layers`, `keyMessages_succ`, `treeRoot_top`): every
layer of the forgery signs its key's honest message. -/
theorem layers_canonical (ω : Sample) (ht : TableOk ω) (hω : ¬ ω.virt.Bad₀) (s : World) (F : SignedMessage)
    (log : QueryLog SigningSpec) (W : WinWitness ω s F log) (hg : PathGood s) (hl : Landed (vIndex ω F)) :
    ∀ k < numLayers, vMessage ω F k = keyMessages ω.data (vKey ω F k) := by
  have hv := verified_layers (impl ω) ω.virt.pk F.message F.signature W.verified
  have hpos := Params.numLayers_pos
  suffices h : ∀ j k, k + j = numLayers - 1 → vMessage ω F k = keyMessages ω.data (vKey ω F k) by
    intro k hk
    exact h (numLayers - 1 - k) k (by omega)
  intro j
  induction j with
  | zero =>
      intro k hk
      refine layer_down ω ht hω s F log W hg hl k (by omega) ?_
      have hk' : k = numLayers - 1 := by omega
      subst hk'
      rw [layerUp_top, treeRoot_top]
      exact hv.1
  | succ j ih =>
      intro k hk
      refine layer_down ω ht hω s F log W hg hl k (by omega) ?_
      have h1 := ih (k + 1) (by omega)
      have h2 : vMessage ω F (k + 1) = rootPayload (vFold ω F k) := rfl
      rw [h2, vKey, keyMessages_succ ω (vIndex ω F) k (by omega)] at h1
      exact bytesLE_injective h1

end H5

end leanSphincs.V2
