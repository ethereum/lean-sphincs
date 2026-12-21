module

public import LeanSphincsFv.Body.Levels.Fors5
public import LeanSphincsFv.Body.Fors

/-!
# FORS tree 5

`tools/generate-fors.py` writes this file.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray}

set_option maxHeartbeats 10000000 in
/-- The index and the opened secret of tree 5. -/
theorem forsHead5 (hfork : .shapella ≤ fork) {base hm P : U256} {S : List U256}
    {F : List (Nat × ByteArray)} {size gas : Nat} (hsize : 0x60 ≤ size) (hS : S.length ≤ 16)
    (hF : ∀ f ∈ F, Apart 10 84 f = true) (hgas : headGas 5 ≤ gas) :
    Hoare fork (Known CODE message (Layout.forsTree 5) (base :: hm :: S) size ((0, P10 P) :: F) gas
        state substate returnData)
      (Known CODE message (Layout.forsLevel 5 0)
        (forsLeafW message.calldata P base hm 5 :: forsT hm 5 :: base :: hm :: S) size
        ((0, P10 P) :: F) (gas - headGas 5) state substate returnData) := by
  rw [show headGas 5 = 95 from rfl] at hgas ⊢
  sp_layout
  iterate 19 sp_stepK
  rw [flatMap_head hF]
  exact Triple.of_imp fun _ h => h.mono mem_cons2

set_option maxHeartbeats 10000000 in
/-- The top level of tree 5, and the store of its root after the roots of the trees before it. -/
theorem forsTop5 (hfork : .shapella ≤ fork) {h t base hm P ra : U256} {S : List U256}
    {R : ByteArray} {gas : Nat} (hR : R.size = 100) (hS : S.length ≤ 16)
    (hgas : topGas 5 t ≤ gas) :
    Hoare fork (Known CODE message (Layout.forsTop 5) (h :: t :: base :: hm :: S) (forsSize 5)
        ((0, P10 P) :: [(0x8a, R), (0x6a, wordBytes ra), (0x60, P10 P)]) gas state substate
        returnData)
      (Known CODE message (Layout.forsTree 6) (base :: hm :: S) (forsSize 6)
        ((0, P10 P) :: [(0x8a, R ++ top20 (lastW message.calldata P
          (bitwiseOr (BitVec.ofNat 256 (10 * 2 ^ 32 + 5)) base) (0x16c + 220 * 5 + 180) t h)),
          (0x6a, wordBytes ra), (0x60, P10 P)]) (gas - topGas 5 t) state substate returnData) := by
  by_cases hb : bitwiseAnd t 1#256 = 0
  · rw [lastW_of_zero hb, show topGas 5 t = 123 by rw [topGas, ite_eq_left hb]; rfl] at *
    sp_layout [forsSize]
    iterate 24 sp_stepK [hR]
    simp only [Nat.reduceAdd, Nat.reduceLeDiff, decide_true, ↓reduceIte, List.cons_append,
      List.nil_append]
    refine Triple.of_imp fun _ h => (Known.append_top20 (s := 0x8a) h (by rw [hR]; evm_fact)
      (by evm_fact)).mono fun f hf => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> evm_fact
  · rw [lastW_of_ne hb, show topGas 5 t = 120 by rw [topGas, ite_eq_right hb]; rfl] at *
    sp_layout [forsSize]
    iterate 23 sp_stepK [hR]
    simp only [Nat.reduceAdd, Nat.reduceLeDiff, decide_true, ↓reduceIte, List.cons_append,
      List.nil_append]
    refine Triple.of_imp fun _ h => (Known.append_top20 (s := 0x8a) h (by rw [hR]; evm_fact)
      (by evm_fact)).mono fun f hf => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> evm_fact

/-- **FORS tree 5.** From its first byte, the tree appends its root to the roots before it. -/
theorem forsTree5 (hfork : .shapella ≤ fork) {R : ByteArray} {gas : Nat} (hR : R.size = 100)
    (hgas : forsGas message 5 ≤ gas) :
    Hoare fork (Known CODE message (Layout.forsTree 5) (forsStack message) (forsSize 5)
        ((0, P10 (pRaw message)) :: forsFacts message R) gas state substate returnData)
      (Known CODE message (Layout.forsTree 6) (forsStack message) (forsSize 6)
        ((0, P10 (pRaw message)) :: forsFacts message (R ++ top20 (forsRootW message 5)))
        (gas - forsGas message 5) state substate returnData) := by
  have hc := climbGas_le (forsT (hmsgW message) 5) 9
  have hc' := climbGas_ge (forsT (hmsgW message) 5) 9
  have ht := topGas_bounds 5 (shrN 9 (forsT (hmsgW message) 5))
  unfold forsGas at hgas ⊢
  refine Triple.seq (forsHead5 hfork (by simp only [forsSize]; omega) (by simp)
    (apart_forsFacts message R) (by omega)) ?_
  rw [show headGas 5 = 95 from rfl] at hgas ⊢
  refine Triple.seq (climb (pc := fun z => Layout.forsLevel 5 z) (N := 9)
    (off := 0x16c + 220 * 5) (fun z => by simp only [Layout.forsLevel]; omega)
    (fun z hz h t g hg => forsLevels5 hfork hz (by simp only [forsSize]; omega) (by simp)
      (apart_forsFacts message R) hg) _ _ 9 le_rfl _ (by omega)) ?_
  rw [show Layout.forsLevel 5 9 = Layout.forsTop 5 by decide]
  exact (forsTop5 hfork hR (by simp) (by omega)).consequence (fun _ h => h)
    fun _ h => Known.gas_eq (by omega) h

end LeanSphincsFv
