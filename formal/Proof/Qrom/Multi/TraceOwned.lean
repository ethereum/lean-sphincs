module

public import Proof.Qrom.Multi.Owner
public import Proof.Qrom.Assembly.EventTrace

@[expose] public section

/-!
# Every verifier trace entry is owned by the verifying key's user

The typed verifier (`Concrete.verify`) of a public key with parameter `P` only queries inputs that
carry `P` as their parsed public field (`field`): tweakable hashes `P ‖ ADRS ‖ x` whose payload is
never `2·20 + 38` bytes (so never `120` bytes in total), and the message digest
`R ‖ P ‖ root ‖ FRAME ‖ m` of `120` bytes. This holds on every execution, for every answer
function and every (possibly malformed) signature (`field_of_mem_trace`).

Hence, for distinct public fields `A` and a key whose parameter encodes `A u`, every input of the
verifier's trace has owner `u` (`owner_of_mem_trace`), independent of its payload: the typed layout,
not a bound on the length, decides the owner.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open leanSphincs.Security leanSphincs.Security.Short Concrete OracleComp Spec QuantumBridge
  Qrom.Graph Qrom.Assembly

variable [Params]

/-- Every queried input on every execution carries the public field `F`. -/
def Carries (F : List UInt8) {α : Type} (oa : OracleComp HashSpec α) : Prop :=
  ∀ f : QueryImpl HashSpec Id, ∀ x ∈ queriedInputs f oa, field x = F

variable {F : List UInt8}

theorem Carries.pure' {α : Type} (a : α) : Carries F (pure a : OracleComp HashSpec α) :=
  fun f x hx ↦ by simp at hx

theorem Carries.bind {α β : Type} {oa : OracleComp HashSpec α} {next : α → OracleComp HashSpec β}
    (h : Carries F oa) (hn : ∀ a, Carries F (next a)) : Carries F (oa >>= next) := fun f x hx ↦ by
  rw [queriedInputs_bind, List.mem_append] at hx
  rcases hx with hx | hx
  · exact h f x hx
  · exact hn _ f x hx

theorem Carries.query {x : HashInput} (h : field x = F) :
    Carries F (oracleHash x : OracleComp HashSpec HashOutput) := fun f y hy ↦ by
  simp only [oracleHash, HasQuery.query] at hy
  rw [← bind_pure (liftM _), queriedInputs_query_bind, queriedInputs_pure] at hy
  rw [List.mem_singleton.mp hy]
  exact h

/-- The field of a tweakable input is its parameter unless the total length is `120`. -/
theorem field_tweakable (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput)
    (h : payload.length ≠ 2 * hashBytes + 38) :
    field (tweakableHashInput parameter domain payload) = bytesLE hashBytes parameter := by
  have h20 := hashBytes_eq
  have hl := tweakableHashInput_length parameter domain payload
  unfold tweakableHashInput at hl ⊢
  rw [List.append_assoc]
  exact field_prefix ((bytesLE_length hashBytes parameter).trans h20)
    (by rw [← List.append_assoc, hl]; omega)

theorem Carries.tweakableHash (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) (h : payload.length ≠ 2 * hashBytes + 38) :
    Carries (bytesLE hashBytes parameter)
      (Concrete.tweakableHash parameter domain payload : OracleComp HashSpec Digest) := by
  unfold Concrete.tweakableHash
  exact Carries.bind (Carries.query (field_tweakable parameter domain payload h))
    fun _ ↦ Carries.pure' _

theorem Carries.sequenceFin {α : Type} {n : Nat} (c : Fin n → OracleComp HashSpec α)
    (h : ∀ i, Carries F (c i)) : Carries F (Concrete.sequenceFin c) := by
  induction n with
  | zero => exact Carries.pure' _
  | succ n ih =>
    rw [Concrete.sequenceFin]
    exact Carries.bind (h 0) fun _ ↦ Carries.bind (ih _ fun i ↦ h i.succ) fun _ ↦ Carries.pure' _

theorem Carries.chainWalk (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chainIdx : ChainIndex) (start : Nat) :
    ∀ steps value, Carries (bytesLE hashBytes parameter)
      (Concrete.chainWalk parameter lay tree leaf chainIdx start steps value :
        OracleComp HashSpec Digest)
  | 0, _ => Carries.pure' _
  | steps + 1, value => by
    rw [Concrete.chainWalk]
    refine Carries.bind (Carries.chainWalk parameter lay tree leaf chainIdx start steps value) ?_
    intro previous
    have := hashBytes_eq
    split
    · exact Carries.tweakableHash _ _ _ (by rw [bytes16_length]; omega)
    · exact Carries.pure' _

theorem Carries.encode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : HashInput) (hmsg : ShortMessage message) (counter : Counter) :
    Carries (bytesLE hashBytes parameter) (Concrete.encode parameter lay tree leaf message counter :
      OracleComp HashSpec (Option Encoding)) := by
  unfold Concrete.encode
  unfold ShortMessage at hmsg
  refine Carries.bind (Carries.query (field_tweakable _ _ _ ?_)) fun _ ↦ Carries.pure' _
  have := hashBytes_eq
  have hb : (bytesBE 4 counter).length = 4 := bytesBE_length 4 counter
  rw [List.length_append, hb]
  omega

theorem Carries.leafHash (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (endpoints : ChainIndex → Digest) :
    Carries (bytesLE hashBytes parameter)
      (Concrete.leafHash parameter lay tree leaf endpoints : OracleComp HashSpec Digest) := by
  have := hashBytes_eq
  exact Carries.tweakableHash _ _ _ (by rw [leafPayload_length, hashBytes_eq]; omega)

theorem Carries.otsLeaf (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : HashInput) (hmsg : ShortMessage message) (counter : Counter)
    (values : ChainIndex → Digest) :
    Carries (bytesLE hashBytes parameter)
      (Concrete.otsLeaf parameter lay tree leaf message counter values :
        OracleComp HashSpec (Option Digest)) := by
  unfold Concrete.otsLeaf
  refine Carries.bind (Carries.encode _ _ _ _ _ hmsg _) ?_
  intro encoding
  cases encoding with
  | none => exact Carries.pure' _
  | some encoding =>
    exact Carries.bind (Carries.sequenceFin _ fun _ ↦ Carries.chainWalk _ _ _ _ _ _ _ _)
      fun _ ↦ Carries.bind (Carries.leafHash _ _ _ _ _) fun _ ↦ Carries.pure' _

theorem Carries.treeFold (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (path : Nat → Digest) :
    ∀ levels value, Carries (bytesLE hashBytes parameter)
      (Concrete.treeFold parameter lay tree leaf path levels value : OracleComp HashSpec Digest)
  | 0, _ => Carries.pure' _
  | levels + 1, value => by
    rw [Concrete.treeFold]
    refine Carries.bind (Carries.treeFold parameter lay tree leaf path levels value) ?_
    intro current
    have := hashBytes_eq
    split <;> exact Carries.tweakableHash _ _ _ (by rw [nodePayload_length]; omega)

theorem Carries.forsFold (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (path : Fin forsHeight → Digest) :
    ∀ levels value, Carries (bytesLE hashBytes parameter)
      (Concrete.forsFold parameter index κ leaf path levels value : OracleComp HashSpec Digest)
  | 0, _ => Carries.pure' _
  | levels + 1, value => by
    rw [Concrete.forsFold]
    refine Carries.bind (Carries.forsFold parameter index κ leaf path levels value) ?_
    intro current
    have := hashBytes_eq
    dsimp only
    split_ifs
    · exact Carries.tweakableHash _ _ _ (by rw [nodePayload_length]; omega)
    · exact Carries.tweakableHash _ _ _ (by rw [nodePayload_length]; omega)
    · exact Carries.pure' _

theorem Carries.forsRecover (parameter : PublicParameter) (index : Index)
    (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) :
    Carries (bytesLE hashBytes parameter)
      (Concrete.forsRecover parameter index leaves opening : OracleComp HashSpec ForsKey) := by
  unfold Concrete.forsRecover Concrete.treeRecover
  have := hashBytes_eq
  refine Carries.bind (Carries.sequenceFin _ fun κ ↦ Carries.bind
    (Carries.tweakableHash _ _ _ (by rw [bytes16_length]; omega))
    fun _ ↦ Carries.forsFold _ _ _ _ _ _ _) fun _ ↦ ?_
  exact Carries.tweakableHash _ _ _ (by rw [rootsPayload_length, hashBytes_eq]; omega)

/-- The field of the message digest input is its parameter. -/
theorem field_messageDigestInput (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) :
    field (messageDigestInput parameter root message randomness) = bytesLE hashBytes parameter := by
  have h20 := hashBytes_eq
  have hl := messageDigestInput_length' parameter root message randomness
  unfold messageDigestInput at hl ⊢
  rw [List.append_assoc (bytesBE hashBytes randomness ++ bytesLE hashBytes parameter)]
  exact field_digest ((bytesBE_length hashBytes randomness).trans h20)
    ((bytesLE_length hashBytes parameter).trans h20) (by rw [← List.append_assoc, hl]; omega)

theorem Carries.messageDigest (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) :
    Carries (bytesLE hashBytes parameter) (Concrete.messageDigest parameter root message randomness :
      OracleComp HashSpec MessageDigest) := by
  unfold Concrete.messageDigest
  refine Carries.bind (Carries.sequenceFin _ fun _ ↦ ?_) fun _ ↦ Carries.pure' _
  unfold Concrete.messageDigestCall
  exact Carries.query (field_messageDigestInput _ _ _ _)

theorem Carries.verifyLayers (parameter : PublicParameter) (index : Index) (signature : Signature) :
    ∀ (n : Nat) (message : HashInput), ShortMessage message →
      Carries (bytesLE hashBytes parameter)
        (Concrete.verifyLayers parameter index signature n message :
          OracleComp HashSpec (Option Digest))
  | 0, _, _ => Carries.pure' _
  | n + 1, message, hmsg => by
    rw [Concrete.verifyLayers]
    split
    · refine Carries.bind (Carries.otsLeaf _ _ _ _ _ hmsg _ _) ?_
      intro value
      cases value with
      | none => exact Carries.pure' _
      | some value =>
        refine Carries.bind (Carries.treeFold _ _ _ _ _ _ value) fun root ↦ ?_
        split
        · exact Carries.pure' _
        · exact Carries.verifyLayers parameter index signature n _ (shortMessage_root root)
    · exact Carries.pure' _

theorem Carries.verify (pk : PublicKey) (message : Message) (signature : Signature) :
    Carries (bytesLE hashBytes pk.parameter)
      (Concrete.verify pk message signature : OracleComp HashSpec Bool) := by
  rw [verify_eq_layers]
  refine Carries.bind (Carries.messageDigest _ _ _ _) fun _ ↦ ?_
  refine Carries.bind (Carries.forsRecover _ _ _ _) fun key ↦ ?_
  refine Carries.bind (Carries.verifyLayers _ _ _ _ _ (shortMessage_root key)) fun value ↦ ?_
  cases value <;> exact Carries.pure' _

/-- **Every input of the verifier's trace carries the key's public field**, on every execution
and for every signature. -/
theorem field_of_mem_trace (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) {x : HashInput}
    (hx : x ∈ SignatureWitness.trace f pk message signature) :
    field x = bytesLE hashBytes pk.parameter :=
  Carries.verify pk message signature f x hx

/-- **`trace_owned`**: for distinct public fields, every input of the verifier's trace of a key
whose parameter encodes `A u` is an address owned by `u`, whatever its payload. -/
theorem owner_of_mem_trace [ShakeTable] {n : ℕ} {A : Fin n → Private.Word} (hA : Function.Injective A)
    {u : Fin n} (f : QueryImpl HashSpec Id) (pk : PublicKey)
    (hP : bytesLE hashBytes pk.parameter = (A u).toList) (message : Message)
    (signature : Signature) {x : HashInput}
    (hx : x ∈ SignatureWitness.trace f pk message signature) :
    owner A (address x) = some u :=
  owner_address hA (fit_of_mem_trace f pk message signature hx).1
    (by rw [field_of_mem_trace f pk message signature hx, hP])

end leanSphincs.QuantumGame.Multi.Shared

end
