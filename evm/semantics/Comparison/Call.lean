module

public import Statements.Evm

@[expose] public section
namespace Comparison.Bridge
open leanSphincs leanSphincs.Evm Spec

/-- Byte-string form of the verifier theorem for interpreters whose native
hash function is opaque in Lean. Only the output width is needed here. -/
theorem call_spec (H : Hashes Id) (sized : Sized H)
    (pk m sig : Bytes) (hpk : pk.length = 40) (hm : m.length = 40)
    (hs : sig.length < 2^64) (g : Nat) (hg : 407000 ≤ g) (out : Bytes) :
    Returns image H (Evm.call pk m sig) g out ↔ out = answer (Id.run (Gen.verify H pk m sig)) := by
  obtain ⟨hp, ep⟩ := padded20 (pk.take 20) (by simp [hpk])
  obtain ⟨hr, er⟩ := padded20 (pk.drop 20) (by simp [hpk])
  obtain ⟨hn, en⟩ := padded8 (m.drop 32) (by simp [hm])
  have run := run_verify H sig (padded (pk.take 20) 12) (padded (pk.drop 20) 12)
    (word (m.take 32)) (padded (m.drop 32) 24) hs g hg
  rw [verify_eq H sized, ep, er, en, bytes_word (m.take 32) (by simp [hm]),
    List.take_append_drop, List.take_append_drop] at run
  simp only [hp, hr, hn, and_self, decide_true, Bool.true_and] at run
  exact ⟨fun h => h.unique run, fun he => he.symm ▸ run⟩

end Comparison.Bridge
