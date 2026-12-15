import Comparison.RejectEthRun
import Comparison.RejectPowdr
import Comparison.RejectVerity
import Comparison.Verifier

namespace Comparison
open leanSphincs leanSphincs.Evm Spec

/-- The observation distinguishes a normal false word from a reverted message. -/
def Observes (ret : Bytes → Prop) (rev : Prop) (result : Option Bool) : Prop :=
  (rev ↔ result = none) ∧ ∀ out, ret out ↔ result.map answer = some out

def resultFor (H : Hashes Id) (c : Input) : Option Bool :=
  (decode c).map fun sig => Evm.verify H sig (load c.data 4) (load c.data 36)
    (load c.data 68) (load c.data 100)

private theorem classify {c : Input} {H : Hashes Id} {ret : Bytes → Prop} {rev : Prop}
    (ok : ∀ {out}, Returns image H c 90938 out → ∀ other, ret other ↔ other = out)
    (bad : Rejects H c 0 [] zero 276 → rev) (exclusive : rev → ∀ out, ¬ret out) :
    Observes ret rev (resultFor H c) := by
  unfold Observes resultFor
  cases h : decode c with
  | none =>
    have r := bad (dispatch_invalid H c h)
    exact ⟨iff_of_true r rfl, fun out => iff_of_false (exclusive r out) (by simp)⟩
  | some sig =>
    have run := ok (run_decoded H c sig h 90938 le_rfl)
    refine ⟨iff_of_false (fun r => exclusive r _ ((run _).mpr rfl)) (by simp), fun out => ?_⟩
    rw [run, Option.map_some, Option.map_some, Option.some.injEq, eq_comm]

theorem resultFor_concrete {H : Hashes Id} (backend : VerifierHashes H concrete) (c : Input) :
    resultFor H c = evmResult c := by
  simp only [resultFor, evmResult, backend.verify_eq, evm_answer_eq]

/-- A wrong length or malformed ABI is independent even of the opaque hash implementations. -/
theorem resultFor_early (H : Hashes Id) (c : Input)
    (bad : ∀ sig, decode c = some sig → sig.length ≠ 6732) : resultFor H c = evmResult c := by
  unfold resultFor evmResult
  cases h : decode c with
  | none => simp only [Option.map_none]
  | some sig =>
    rw [Option.map_some, Option.map_some, ← evm_answer_eq]
    simp only [Evm.verify, ite_eq_left (bad sig h)]

private theorem paid {g : Nat} (hg : 90938 ≤ g) : 276 + memCost 950 ≤ g :=
  Nat.le_trans (by decide : 276 + memCost 950 ≤ 90938) hg

namespace Eth

theorem all_inputs (static : Bool) (c : Input) (g : Nat) (hg : 90938 ≤ g) :
    Observes (ReturnsDataIn static c g) (RevertsIn static c g) (evmResult c) := by
  have link : VerifierHashes hashes concrete := by rw [hashes_eq]; exact fun _ _ => rfl
  rw [← resultFor_concrete link]
  refine classify ?_ (fun h => rejects static h (paid hg)) RevertsIn.not_returns
  rintro out ⟨cap, credit, bound, run⟩ other
  have f : ReturnsDataIn static c g out := forward sound ⟨cap, credit, bound.trans hg, run⟩
  exact ⟨fun r => unique r f, fun h => h.symm ▸ f⟩

end Eth

namespace Pw

theorem all_inputs (static : Bool) (c : Input) (g : Nat) (hg : 90938 ≤ g) :
    Observes (ReturnsDataIn static c g) (RevertsIn static c g) (resultFor hashes c) := by
  refine classify ?_ (fun h => rejects static h (paid hg)) RevertsIn.not_returns
  rintro out ⟨cap, credit, bound, run⟩ other
  have f : ReturnsDataIn static c g out := forward sound ⟨cap, credit, bound.trans hg, run⟩
  exact ⟨fun r => unique r f, fun h => h.symm ▸ f⟩

end Pw

namespace Ve

theorem all_inputs (static : Bool) (c : Input) (g : Nat) (hg : 90938 ≤ g) (fits : g < 2^256) :
    Observes (ReturnsDataIn static c g) (RevertsIn static c g) (resultFor hashes c) :=
  classify (fun h => (of_execution (execute sound hg fits h)).2)
    (fun h => rejects static fits h (paid hg)) RevertsIn.not_returns

end Ve

/-- Only agreement of the words consumed at six verifier input sizes is required,
not equality of functions on all ByteArrays or a specification of the entire FFI. -/
theorem frame_agreement (pw : VerifierHashes Pw.hashes concrete) (ve : VerifierHashes Ve.hashes concrete)
    (static : Bool) (c : Input) (g : Nat) (hg : 90938 ≤ g) (fits : g < 2^256) :
    Observes (Eth.ReturnsDataIn static c g) (Eth.RevertsIn static c g) (evmResult c) ∧
    Observes (Pw.ReturnsDataIn static c g) (Pw.RevertsIn static c g) (evmResult c) ∧
    Observes (Ve.ReturnsDataIn static c g) (Ve.RevertsIn static c g) (evmResult c) := by
  refine ⟨Eth.all_inputs static c g hg, ?_, ?_⟩
  · rw [← resultFor_concrete pw]; exact Pw.all_inputs static c g hg
  · rw [← resultFor_concrete ve]; exact Ve.all_inputs static c g hg fits

end Comparison
