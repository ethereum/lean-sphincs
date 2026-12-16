import Comparison.GeasEth
import Comparison.GeasPw
import Comparison.GeasVe
import Comparison.Verifier
import Statements.Geas

namespace Comparison
open leanSphincs leanSphincs.Evm Spec Bridge

/-- Observable equivalence at frame entry, including failure versus a normal
zero word. The raw interpreter fetches instructions from the deployed bytes. -/
def GeasAgreement (ret : Bytes → Prop) (rev : Prop) (H : Hashes Id) (c : Input) (g : Nat) : Prop :=
  let run := Geas.Exec Geas.deployed H c (SmallStep.start g)
  (rev ↔ run (.revert [])) ∧ ∀ b, ret b ↔ run (.ret b)

private theorem agree {ret : Bytes → Prop} {rev : Prop} {H : Hashes Id} {c : Input} {g : Nat}
    (hg : 76552 ≤ g) (h : Matches ret rev (Geas.resultFor H c)) : GeasAgreement ret rev H c g := by
  exact ⟨h.1.trans (eq_comm.trans (Geas.runtime _ _ _ hg _).symm),
    fun b => (h.2 b).trans (eq_comm.trans (Geas.runtime _ _ _ hg _).symm)⟩

/-- The unmodified hash interfaces suffice for equivalence with the local
instruction interpreter using the respective model's own Keccak operation. -/
theorem geas_upstream (s : Bool) (c : Input) (g : Nat) (hg : 76552 ≤ g) (fits : g < 2^256) :
    GeasAgreement (Eth.GeasReturns s c g) (Eth.GeasReverts s c g) concrete c g ∧
    GeasAgreement (Pw.GeasReturns s c g) (Pw.GeasReverts s c g) Pw.hashes c g ∧
    GeasAgreement (Ve.GeasReturns s c g) (Ve.GeasReverts s c g) Ve.hashes c g := by
  have eth := Eth.geas_observes s c g hg _ (Geas.run Eth.hashes c)
  rw [Eth.hashes_eq] at eth
  exact ⟨agree hg eth, agree hg (Pw.geas_observes s c g hg _ (Geas.run _ _)),
    agree hg (Ve.geas_observes s c g hg fits _ (Geas.run _ _))⟩

/-- No assumption on opaque Keccak is needed when the dispatcher returns
false or reverts before hashing. -/
theorem geas_early (s : Bool) (c : Input) (g : Nat) (hg : 76552 ≤ g) (fits : g < 2^256)
    (early : Geas.dispatch c ≠ some true) :
    Matches (Eth.GeasReturns s c g) (Eth.GeasReverts s c g) (geasResult c) ∧
    Matches (Pw.GeasReturns s c g) (Pw.GeasReverts s c g) (geasResult c) ∧
    Matches (Ve.GeasReturns s c g) (Ve.GeasReverts s c g) (geasResult c) := by
  have run (H : Hashes Id) : Geas.Done H c 0 [] zero (geasResult c) 76378 := by
    rw [← Geas.result_early H c early]; exact Geas.run _ _
  exact ⟨Eth.geas_observes s c g hg _ (run _), Pw.geas_observes s c g hg _ (run _),
    Ve.geas_observes s c g hg fits _ (run _)⟩

/-- Upstream cross-model comparison requires only the six input lengths
actually hashed. No assumption on the interpreter's recursion bound is made. -/
theorem geas_frames (pw : VerifierHashes Pw.hashes concrete) (ve : VerifierHashes Ve.hashes concrete)
    (s : Bool) (c : Input) (g : Nat) (hg : 76552 ≤ g) (fits : g < 2^256) :
    Matches (Eth.GeasReturns s c g) (Eth.GeasReverts s c g) (geasResult c) ∧
    Matches (Pw.GeasReturns s c g) (Pw.GeasReverts s c g) (geasResult c) ∧
    Matches (Ve.GeasReturns s c g) (Ve.GeasReverts s c g) (geasResult c) ∧
    ∃ bound, ∀ fuel, bound ≤ fuel → Ve.GeasAt s c g fuel (geasResult c) := by
  have run {H : Hashes Id} (eq : VerifierHashes H concrete) : Geas.Done H c 0 [] zero (geasResult c) 76378 := by
    rw [← Geas.result_eq eq]; exact Geas.run _ _
  exact ⟨Eth.geas_observes s c g hg _ (run (by rw [Eth.hashes_eq]; exact fun _ _ => rfl)),
    Pw.geas_observes s c g hg _ (run pw), Ve.geas_observes s c g hg fits _ (run ve),
    Ve.geas_eventual s c g hg fits _ (run ve)⟩

end Comparison

/-- info: 'Comparison.geas_upstream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.geas_upstream

/-- info: 'Comparison.geas_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.geas_frames

/-- info: 'Comparison.geas_early' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.geas_early
