module

public import VerifierPowdr.Helpers
public import VerifierPowdr.Sponge

@[expose] public section
namespace Comparison.Pw
open leanSphincs leanSphincs.Evm Spec

/-- The implementation named in powdr's `implemented_by` computes the local
Keccak digest, including powdr's big-endian packing into a 256-bit word. -/
theorem implementation_eq (b : Bytes) :
    Spec.be 32 (EvmSemantics.keccak256Impl ⟨b.toArray⟩).toNat = concrete.keccak256 b := by
  rw [EvmSemantics.keccak256Impl, bigEndian, sponge_eq, List.toList_toArray]
  change Spec.be 32 (Spec.toNat (concrete.keccak256 b) % 2^256) = concrete.keccak256 b
  rw [show (2:Nat)^256 = 256^32 by decide, be_mod]
  have eq := be_toNat (concrete.keccak256 b)
  rw [concrete_sized b] at eq
  exact eq

theorem hashes_eq_of_backend (backend : EvmSemantics.keccak256 = EvmSemantics.keccak256Impl) :
    hashes = concrete := by
  have h : hashes.keccak256 = concrete.keccak256 := by
    funext b
    change Spec.be 32 (EvmSemantics.keccak256 ⟨b.toArray⟩).toNat = concrete.keccak256 b
    rw [backend, implementation_eq]
  exact congrArg (fun k => { concrete with keccak256 := k }) h

end Comparison.Pw

/-- info: 'Comparison.Pw.implementation_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Pw.implementation_eq
