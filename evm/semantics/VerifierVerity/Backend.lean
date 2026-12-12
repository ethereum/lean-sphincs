import VerifierVerity.Sponge
import VerifierVerity.Bytes

namespace Comparison.Ve
open leanSphincs leanSphincs.Evm Spec

theorem hashes_eq_of_backend (backend : ffi.KEC = KeccakEngine.keccak256) : hashes = concrete := by
  have h : hashes.keccak256 = concrete.keccak256 := by
    funext b
    change bytes (digest ⟨b.toArray⟩).toBitVec = concrete.keccak256 b
    rw [digest, backend, fromBE, sponge_eq, List.toList_toArray]
    exact bytes_word _ (concrete_sized b)
  exact congrArg (fun k => { concrete with keccak256 := k }) h

end Comparison.Ve
