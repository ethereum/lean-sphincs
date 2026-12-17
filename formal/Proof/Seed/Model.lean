module

public import Proof.Seed.Guess
public import Proof.Seed.Slots
public import Proof.Scheme.Pruning

@[expose] public section

/-! The prepared key material, sampled without a seed: a 256-bit value for the public parameter and one
per secret, of which the first `n` bytes are read. A table of SHAKE256 answers agrees with the material
at a seed when its answers at the derivations of the seed give these values. -/

open OracleComp OracleSpec

namespace leanSphincs.Security.SeedModel

variable [Params]

abbrev OtsPosition := Layer × TreeIndex × LeafIndex × ChainIndex
abbrev ForsPosition := Index × FTree × FLeaf
abbrev SecretPosition := OtsPosition ⊕ (ForsPosition ⊕ Fin maxLayerHeight)
abbrev SecretOutputs := SecretPosition → HashOutput

instance forsPositionDecEq : DecidableEq ForsPosition := inferInstance
instance otsPositionDecEq : DecidableEq OtsPosition := inferInstance
instance secretPositionDecEq : DecidableEq SecretPosition :=
  @instDecidableEqSum _ _ otsPositionDecEq (@instDecidableEqSum _ _ forsPositionDecEq inferInstance)
instance secretPositionFintype : Fintype SecretPosition := inferInstance
noncomputable instance secretOutputsFintype : Fintype SecretOutputs := Pi.instFintype

attribute [local instance] Classical.propDecidable

/-- The material: a 256-bit value for the public parameter (`material.1`) and one per secret (`material.2`). -/
abbrev Material := HashOutput × SecretOutputs

def parameter (material : Material) : PublicParameter := truncateHash material.1

noncomputable opaque secretOutputsSampleableType : SampleableType SecretOutputs :=
  SampleableType.ofFintype SecretOutputs

noncomputable local instance : SampleableType SecretOutputs := secretOutputsSampleableType

/-- The value whose first `n` bytes are the public parameter. -/
noncomputable def sampleKeyOutputs : ProbComp HashOutput := $ᵗ HashOutput

noncomputable def sampleMaterial : ProbComp Material := do
  let keyOutput ← sampleKeyOutputs
  let outputs ← $ᵗ SecretOutputs
  return (keyOutput, outputs)

/-- The SHAKE256 call that gives a secret: a call of its one-time key or of its FORS tree (`i / 6`),
or the surrogates'. -/
def secretDomain : SecretPosition → KeygenDomain
  | .inl (lay, tree, leaf, chain) => .ots lay tree leaf (otsCallOf chain)
  | .inr (.inl (index, κ, leaf)) => .fors index κ (forsCallOf leaf)
  | .inr (.inr _) => .surrogates

/-- The part of the answer of its derivation that a secret is: `i % 6` in a call of a one-time key or
of a FORS tree. -/
def secretSlot : SecretPosition → Fin shakeSlots
  | .inl (_, _, _, chain) => ⟨chain.val % secretsPerCall, mod_lt_shakeSlots _⟩
  | .inr (.inl (_, _, leaf)) => ⟨leaf.val % secretsPerCall, mod_lt_shakeSlots _⟩
  | .inr (.inr level) => ⟨surrogateSlot level.val, surrogateSlot_lt_shakeSlots level⟩

theorem secretDomain_slot_injective {p p' : SecretPosition}
    (hd : secretDomain p = secretDomain p') (hs : secretSlot p = secretSlot p') : p = p' := by
  rcases p with ⟨lay, tree, leaf, chain⟩ | ⟨index, κ, leaf⟩ | level <;>
    rcases p' with ⟨lay', tree', leaf', chain'⟩ | ⟨index', κ', leaf'⟩ | level' <;>
    simp only [secretDomain, KeygenDomain.ots.injEq, KeygenDomain.fors.injEq, reduceCtorEq] at hd
  · obtain ⟨rfl, rfl, rfl, hc⟩ := hd
    have h1 := congrArg Fin.val hc
    have h2 := congrArg Fin.val hs
    simp only [secretSlot, otsCallOf] at h1 h2
    rw [Fin.ext (show chain.val = chain'.val by unfold secretsPerCall at h1 h2; omega)]
  · obtain ⟨rfl, rfl, hc⟩ := hd
    have h1 := congrArg Fin.val hc
    have h2 := congrArg Fin.val hs
    simp only [secretSlot, forsCallOf] at h1 h2
    rw [Fin.ext (show leaf.val = leaf'.val by unfold secretsPerCall at h1 h2; omega)]
  · have := congrArg Fin.val hs
    simp only [secretSlot] at this
    rw [surrogateSlot_injective this]

theorem truncateHash_toNat (output : HashOutput) :
    (truncateHash output).toNat = output.toNat % 2 ^ digestBits := by
  rw [truncateHash, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

theorem upperHash_toNat (output : HashOutput) :
    (upperHash output).toNat = output.toNat / 2 ^ digestBits % 2 ^ digestBits := by
  rw [upperHash, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

/-- `T ‖ ADRS ‖ S`, the key derivation of the seed: its SHAKE256 answer gives `P` and `SK.prf`. -/
def keysInput (seed : MasterSeed) : HashInput := keygenHashInput keyTag .keys seed

/-- The table of SHAKE256 answers gives the secrets of the material at the seed. -/
def TableAgreement [ShakeTable] (seed : MasterSeed) (material : Material) : Prop :=
  (∀ lay tree leaf chain, secretOf (chain.val % secretsPerCall) (ShakeTable.fn
      (keygenHashInput (parameter material) (.ots lay tree leaf (otsCallOf chain)) seed)) =
        truncateHash (material.2 (.inl (lay, tree, leaf, chain)))) ∧
    (∀ index κ leaf, secretOf (leaf.val % secretsPerCall) (ShakeTable.fn
      (keygenHashInput (parameter material) (.fors index κ (forsCallOf leaf)) seed)) =
        truncateHash (material.2 (.inr (.inl (index, κ, leaf))))) ∧
    ∀ level : Fin maxLayerHeight, secretOf (surrogateSlot level.val) (ShakeTable.fn
      (keygenHashInput (parameter material) .surrogates seed)) =
        truncateHash (material.2 (.inr (.inr level)))

/-- The parts of the answer of a derivation: the material's secrets, zero where no call reads. -/
noncomputable def materialSlots (outputs : SecretOutputs) :
    KeygenDomain → Fin shakeSlots → Digest
  | .ots lay tree leaf call, j =>
      if h : j.val < secretsPerCall ∧ secretsPerCall * call.val + j.val < numChains then
        truncateHash (outputs (.inl (lay, tree, leaf, ⟨secretsPerCall * call.val + j.val, h.2⟩)))
      else 0
  | .fors index κ call, j =>
      if h : j.val < secretsPerCall ∧ secretsPerCall * call.val + j.val < 2 ^ forsHeight then
        truncateHash (outputs (.inr (.inl (index, κ, ⟨secretsPerCall * call.val + j.val, h.2⟩))))
      else 0
  | .surrogates, j =>
      if h : ∃ level : Fin maxLayerHeight, surrogateSlot level.val = j.val then
        truncateHash (outputs (.inr (.inr (Classical.choose h))))
      else 0
  | .keys, _ => 0

theorem materialSlots_ots (outputs : SecretOutputs) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chain : ChainIndex) :
    materialSlots outputs (.ots lay tree leaf (otsCallOf chain)) ⟨chain.val % secretsPerCall, mod_lt_shakeSlots _⟩ =
      truncateHash (outputs (.inl (lay, tree, leaf, chain))) := by
  have hc : secretsPerCall * (otsCallOf chain).val + chain.val % secretsPerCall = chain.val :=
    Nat.div_add_mod _ _
  have h : chain.val % secretsPerCall < secretsPerCall ∧
      secretsPerCall * (otsCallOf chain).val + chain.val % secretsPerCall < numChains :=
    ⟨mod_secretsPerCall_lt _, by rw [hc]; exact chain.isLt⟩
  simp only [materialSlots]
  rw [dite_eq_left h]
  exact congrArg (fun c ↦ truncateHash (outputs (.inl (lay, tree, leaf, c)))) (Fin.ext hc)

theorem materialSlots_fors (outputs : SecretOutputs) (index : Index) (κ : FTree) (leaf : FLeaf) :
    materialSlots outputs (.fors index κ (forsCallOf leaf)) ⟨leaf.val % secretsPerCall, mod_lt_shakeSlots _⟩ =
      truncateHash (outputs (.inr (.inl (index, κ, leaf)))) := by
  have hc : secretsPerCall * (forsCallOf leaf).val + leaf.val % secretsPerCall = leaf.val :=
    Nat.div_add_mod _ _
  have h : leaf.val % secretsPerCall < secretsPerCall ∧
      secretsPerCall * (forsCallOf leaf).val + leaf.val % secretsPerCall < 2 ^ forsHeight :=
    ⟨mod_secretsPerCall_lt _, by rw [hc]; exact leaf.isLt⟩
  simp only [materialSlots]
  rw [dite_eq_left h]
  exact congrArg (fun l ↦ truncateHash (outputs (.inr (.inl (index, κ, l))))) (Fin.ext hc)

theorem materialSlots_surrogates (outputs : SecretOutputs) (level : Fin maxLayerHeight) :
    materialSlots outputs .surrogates ⟨surrogateSlot level.val, surrogateSlot_lt_shakeSlots level⟩ =
      truncateHash (outputs (.inr (.inr level))) := by
  have h : ∃ level' : Fin maxLayerHeight, surrogateSlot level'.val = surrogateSlot level.val :=
    ⟨level, rfl⟩
  simp only [materialSlots, dite_eq_left h]
  rw [surrogateSlot_injective (Classical.choose_spec h)]

/-- A table of SHAKE256 answers that gives the secrets of the material at every seed. -/
@[reducible] noncomputable def materialTable (material : Material) : ShakeTable where
  fn input :=
    if h : ∃ parameter domain seed, keygenHashInput parameter domain seed = input then
      joinSlots (materialSlots material.2 (Classical.choose (Classical.choose_spec h)))
    else 0

theorem materialTable_fn (material : Material) (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) :
    (materialTable material).fn (keygenHashInput parameter domain seed) =
      joinSlots (materialSlots material.2 domain) := by
  have h : ∃ parameter' domain' seed',
      keygenHashInput parameter' domain' seed' = keygenHashInput parameter domain seed :=
    ⟨parameter, domain, seed, rfl⟩
  show (if h : ∃ parameter' domain' seed',
      keygenHashInput parameter' domain' seed' = keygenHashInput parameter domain seed then
      joinSlots (materialSlots material.2 (Classical.choose (Classical.choose_spec h))) else 0) = _
  rw [dite_eq_left h]
  obtain ⟨seed', hseed⟩ := Classical.choose_spec (Classical.choose_spec h)
  rw [(keygenInput_injective hseed).2.1]

theorem materialTable_agreement (material : Material) (seed : MasterSeed) :
    @TableAgreement _ (materialTable material) seed material := by
  refine ⟨fun lay tree leaf chain => ?_, fun index κ leaf => ?_, fun level => ?_⟩
  · show secretOf (chain.val % secretsPerCall) ((materialTable material).fn _) = _
    rw [materialTable_fn, secretOf_joinSlots (mod_lt_shakeSlots _), materialSlots_ots]
  · show secretOf (leaf.val % secretsPerCall) ((materialTable material).fn _) = _
    rw [materialTable_fn, secretOf_joinSlots (mod_lt_shakeSlots _), materialSlots_fors]
  · show secretOf (surrogateSlot level.val) ((materialTable material).fn _) = _
    rw [materialTable_fn, secretOf_joinSlots (surrogateSlot_lt_shakeSlots level),
      materialSlots_surrogates]

/-- The table gives the material's public parameter and `SK.prf` at the key derivation of the seed. -/
def KeysAgreement [ShakeTable] (seed : MasterSeed) (material : Material) (prf : HashOutput) : Prop :=
  keyParameter (ShakeTable.fn (keysInput seed)) = parameter material ∧
    keyPrf (ShakeTable.fn (keysInput seed)) = prf

theorem eval_ots_prepared [ShakeTable] (f : QueryImpl HashSpec Id) (seed : MasterSeed)
    (material : Material) (h : TableAgreement seed material) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chain : ChainIndex) :
    evalWithAnswerFn f (Seeded.otsStart (parameter material) lay tree leaf chain seed :
      OracleComp HashSpec Digest) = truncateHash (material.2 (.inl (lay, tree, leaf, chain))) := by
  rw [← h.1 lay tree leaf chain]
  exact Completeness.otsSecret_eq f _ lay tree leaf seed chain

theorem eval_fors_prepared [ShakeTable] (f : QueryImpl HashSpec Id) (seed : MasterSeed)
    (material : Material) (h : TableAgreement seed material) (index : Index) (κ : FTree)
    (leaf : FLeaf) :
    evalWithAnswerFn f (Seeded.forsSecret (parameter material) index κ leaf seed :
      OracleComp HashSpec Digest) = truncateHash (material.2 (.inr (.inl (index, κ, leaf)))) := by
  rw [← h.2.1 index κ leaf]
  exact Completeness.forsSecretValue_eq f _ index κ seed leaf

theorem surrogate_prepared [ShakeTable] (seed : MasterSeed)
    (material : Material) (h : TableAgreement seed material) (level : Fin maxLayerHeight) :
    Completeness.surrogateValue (parameter material) seed level.val =
      truncateHash (material.2 (.inr (.inr level))) :=
  h.2.2 level

end leanSphincs.Security.SeedModel
