module

public import LeanSphincsFv.Body.Levels.Fors12
public import LeanSphincsFv.Body.Fors

/-!
# FORS tree 12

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
/-- The index and the opened secret of tree 12. -/
theorem forsHead12 (hfork : .shapella ≤ fork) {base hm P : U256} {S : List U256}
    {F : List (Nat × ByteArray)} {size gas : Nat} (hsize : 0x60 ≤ size) (hS : S.length ≤ 16)
    (hF : ∀ f ∈ F, Apart 10 84 f = true) (hgas : headGas 12 ≤ gas) :
    Hoare fork (Known CODE message (Layout.forsTree 12) (base :: hm :: S) size ((0, P10 P) :: F) gas
        state substate returnData)
      (Known CODE message (Layout.forsLevel 12 0)
        (forsLeafW message.calldata P base hm 12 :: forsT hm 12 :: base :: hm :: S) size
        ((0, P10 P) :: F) (gas - headGas 12) state substate returnData) := by
  rw [show headGas 12 = 95 from rfl] at hgas ⊢
  sp_layout
  iterate 19 sp_stepK
  rw [flatMap_head hF]
  exact Triple.of_imp fun _ h => h.mono mem_cons2

set_option maxHeartbeats 10000000 in
/-- The top level of tree 12, and the store of its root after the roots of the trees before it. -/
theorem forsTop12 (hfork : .shapella ≤ fork) {h t base hm P ra : U256} {S : List U256}
    {R : ByteArray} {gas : Nat} (hR : R.size = 240) (hS : S.length ≤ 16)
    (hgas : topGas 12 t ≤ gas) :
    Hoare fork (Known CODE message (Layout.forsTop 12) (h :: t :: base :: hm :: S) (forsSize 12)
        ((0, P10 P) :: [(0x8a, R), (0x6a, wordBytes ra), (0x60, P10 P)]) gas state substate
        returnData)
      (Known CODE message (Layout.forsTree 13) (base :: hm :: S) (forsSize 13)
        ((0, P10 P) :: [(0x8a, R ++ top20 (lastW message.calldata P
          (bitwiseOr (BitVec.ofNat 256 (10 * 2 ^ 32 + 12)) base) (0x16c + 220 * 12 + 180) t h)),
          (0x6a, wordBytes ra), (0x60, P10 P)]) (gas - topGas 12 t) state substate returnData) := by
  by_cases hb : bitwiseAnd t 1#256 = 0
  · rw [lastW_of_zero hb, show topGas 12 t = 120 by rw [topGas, ite_eq_left hb]; rfl] at *
    sp_layout [forsSize]
    iterate 24 sp_stepK [hR]
    simp only [Nat.reduceAdd, Nat.reduceLeDiff, decide_true, ↓reduceIte, List.cons_append,
      List.nil_append]
    refine Triple.of_imp fun _ h => (Known.append_top20 (s := 0x8a) h (by rw [hR]; evm_fact)
      (by evm_fact)).mono fun f hf => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> evm_fact
  · rw [lastW_of_ne hb, show topGas 12 t = 117 by rw [topGas, ite_eq_right hb]; rfl] at *
    sp_layout [forsSize]
    iterate 23 sp_stepK [hR]
    simp only [Nat.reduceAdd, Nat.reduceLeDiff, decide_true, ↓reduceIte, List.cons_append,
      List.nil_append]
    refine Triple.of_imp fun _ h => (Known.append_top20 (s := 0x8a) h (by rw [hR]; evm_fact)
      (by evm_fact)).mono fun f hf => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> evm_fact

/-- **FORS tree 12.** From its first byte, the tree appends its root to the roots before it. -/
theorem forsTree12 (hfork : .shapella ≤ fork) {R : ByteArray} {gas : Nat} (hR : R.size = 240)
    (hgas : forsGas message 12 ≤ gas) :
    Hoare fork (Known CODE message (Layout.forsTree 12) (forsStack message) (forsSize 12)
        ((0, P10 (pRaw message)) :: forsFacts message R) gas state substate returnData)
      (Known CODE message (Layout.forsTree 13) (forsStack message) (forsSize 13)
        ((0, P10 (pRaw message)) :: forsFacts message (R ++ top20 (forsRootW message 12)))
        (gas - forsGas message 12) state substate returnData) := by
  have hc := climbGas_le (forsT (hmsgW message) 12) 9
  have hc' := climbGas_ge (forsT (hmsgW message) 12) 9
  have ht := topGas_bounds 12 (shrN 9 (forsT (hmsgW message) 12))
  unfold forsGas at hgas ⊢
  refine Triple.seq (forsHead12 hfork (by simp only [forsSize]; omega) (by simp)
    (apart_forsFacts message R) (by omega)) ?_
  rw [show headGas 12 = 95 from rfl] at hgas ⊢
  refine Triple.seq (climb (pc := fun z => Layout.forsLevel 12 z) (N := 9)
    (off := 0x16c + 220 * 12) (fun z => by simp only [Layout.forsLevel]; omega)
    (fun z hz h t g hg => forsLevels12 hfork hz (by simp only [forsSize]; omega) (by simp)
      (apart_forsFacts message R) hg) _ _ 9 le_rfl _ (by omega)) ?_
  rw [show Layout.forsLevel 12 9 = Layout.forsTop 12 by decide]
  exact (forsTop12 hfork hR (by simp) (by omega)).consequence (fun _ h => h)
    fun _ h => Known.gas_eq (by omega) h

end LeanSphincsFv
