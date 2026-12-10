import Evm.EY.Sim

/-!
# The whole contract under EVMYulLean

EVMYulLean, running the translated body of `LeanSphincs.sol` on the six inputs, halts with exactly the
bytes our semantics returns.
-/

namespace leanSphincs.EY
open EvmYul EvmYul.Yul EvmYul.Yul.Ast leanSphincs.Evm

set_option allowUnsafeReducibility true in
attribute [local reducible] EvmYul.Identifier

section
variable (P : Program) (N : Parse.Names) (c : Ctx)

/-- The body's variables at the start: the six inputs. -/
def store0 (as : List UInt256) : VarStore :=
  (((N.main : List Identifier).take 6).zip as).foldr (fun p st ↦ st.insert p.1 p.2) default

theorem top (hz : ZeroesSpec) (hk : KecSpec c) (hwf : wfProg P N = true) (as : List UInt256) (has : as.length = 6)
    (sh : SharedState .Yul) (hg : Good P N c sh) (hm : ∀ i, mb sh.memory i = 0) (F : ℕ)
    (hF : needSs P 8 P.body ≤ F) (out : Bytes) (hrun : run P c (as.map tw) = some out) :
    Halts (Yul.exec F (trProg P N).dispatcher none (.Ok sh (store0 N as))) out := by
  have hw := hwf
  unfold wfProg at hw
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Bool.not_eq_eq_eq_not, Bool.not_true] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hnd⟩, h6⟩, hB6⟩, hwb⟩, hlv⟩ := hw
  unfold run at hrun
  split at hrun
  · rename_i out' h
    cases hrun
    have hAg : Ag P N c N.main (mainB P N) ⟨fun _ ↦ 0, fun i ↦ (as.map tw).getD i 0⟩ sh (store0 N as) := by
      refine ⟨hg, hm, envag_init hnd h6 as has, ?_⟩
      intro i k hk
      by_cases hi : i < 6
      · rw [hB6 i hi] at hk; cases hk
      · show ((as.map tw).getD i 0).toNat ≤ k
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
        simp
    exact simSs P N c hz hk hwf 8 P.body F N.main (mainB P N) false _ sh _ _ hnd hwb hF
      (fun h' ↦ by rw [hlv] at h'; cases h') (fun h' ↦ by cases h') hAg h
  · cases hrun

end

end leanSphincs.EY
