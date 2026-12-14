module

public import Proof.Qrom.Multi.Owner
public import Proof.Qrom.Assembly.Registry

@[expose] public section

/-!
# Every nonempty judge target has its user as owner

For distinct public fields `A`, a value in the judge's target `tgtH` of user `u` at an address `z`
forces `owner A z = some u` (`owner_of_mem_tgtH`), whatever `z` is:

* a structural target needs `parseFields` to succeed, so the bytes are `P ‖ ADRS ‖ payload` with
  a payload of other than `2 n + 56` bytes, hence not of length `132` (`owner_of_mem_targets`);
* a coverage target is at a digest cell, an encoding target at an encoding cell and a label
  target at a structural cell of `u`, all with field `P`.

Off-image labels and unrelated inputs therefore contribute to no other user's target. For the
staged registry of a profile (`Staged.targets`) this is `owner_of_mem_targets_staged`.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Security.GraphView Concrete
  _root_.Quantum _root_.Quantum.Qrom Qrom.Graph Qrom.Assembly Qrom.Assembly.Coordinates
  Qrom.Assembly.Staged leanSphincs.Quantum.Fibers

variable {n : ℕ} {A : Fin n → Word}

section params

variable [Params]

/-- **A structural target is owned**: an input with a target parses as `P ‖ ADRS ‖ payload`. -/
theorem owner_of_mem_targets (hA : Function.Injective A) {u : Fin n} {P : PublicParameter}
    (hP : bytesLE hashBytes P = (A u).toList) {tab : TargetAssignment.Table} {z : Address}
    {d : Digest} (h : d ∈ TargetAssignment.targets P tab (unaddr z)) : owner A z = some u := by
  cases hp : TargetAssignment.parseFields P (unaddr z) with
  | none => simp [TargetAssignment.targets, hp] at h
  | some fields =>
    obtain ⟨pl, hpl, he⟩ := (TargetAssignment.parseFields_some_iff _ _ _).1 hp
    have h18 := hashBytes_eq
    have hb : (bytesLE hashBytes P).length = 18 := (bytesLE_length hashBytes P).trans h18
    have hf : (fieldBytes fields).length = 22 := fieldBytes_length fields
    refine (owner_eq_some_iff hA).2 ?_
    rw [he, List.append_assoc, field_prefix hb (by
      rw [List.length_append, List.length_append, hb, hf]; omega), hP]

variable (P : PublicParameter) (ots : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
  (fts : ForsSecrets) (sur : Fin maxLayerHeight → Digest) (v : Act → DigestResponse)
  (root : Digest) (S : KeptDisclosures) (ex : Address → Prop) (sel : SelMem)
  (hard static : Address → Prop)

/-- **Every nonempty judge target is owned by its user.** -/
theorem owner_of_mem_tgtH (hA : Function.Injective A) {u : Fin n}
    (hP : bytesLE hashBytes P = (A u).toList) {z : Address} {y : DigestResponse}
    (hy : y ∈ tgtH P ots fts sur v root S ex sel hard static z) : owner A z = some u := by
  rcases hy with ((hs | hc) | he) | hl
  · exact owner_of_mem_targets hA hP hs
  · exact owner_digestCell hA hP hc.1
  · obtain ⟨K, hK, -⟩ := he.2
    exact owner_encCell hA hP hK
  · obtain ⟨-, t, rfl, -⟩ := hl
    exact owner_cell hA hP ots fts sur t v

end params

variable (p : Profile)

/-- **The staged targets of user `u` are owned by `u`.** -/
theorem owner_of_mem_targets_staged (hA : Function.Injective A) (u : Fin n)
    (w : @Staged.World p.params) (H : Address → DigestResponse) (j : @Journal p.params)
    (d : Multiset (@ForsPrice.View p.params)) {z : Address} {y : DigestResponse}
    (hy : y ∈ Staged.targets p (A u) w H j d z) : owner A z = some u := by
  let _ := p.params
  exact owner_of_mem_tgtH _ _ _ _ _ _ _ _ _ _ _ hA (bytes_par p (A u) (tab w)) hy

/-- Off its owner, the staged target of a user is empty. -/
theorem targets_staged_eq_empty (hA : Function.Injective A) (u : Fin n)
    (w : @Staged.World p.params) (H : Address → DigestResponse) (j : @Journal p.params)
    (d : Multiset (@ForsPrice.View p.params)) {z : Address} (hz : owner A z ≠ some u) :
    Staged.targets p (A u) w H j d z = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hy ↦ hz (owner_of_mem_targets_staged p hA u w H j d hy)

end leanSphincs.QuantumGame.Multi.Shared

end
