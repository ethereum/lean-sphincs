module

public import LeanSphincsFv.Body.Trees.Tree0
public import LeanSphincsFv.Body.Trees.Tree1
public import LeanSphincsFv.Body.Trees.Tree2
public import LeanSphincsFv.Body.Trees.Tree3
public import LeanSphincsFv.Body.Trees.Tree4
public import LeanSphincsFv.Body.Trees.Tree5
public import LeanSphincsFv.Body.Trees.Tree6
public import LeanSphincsFv.Body.Trees.Tree7
public import LeanSphincsFv.Body.Trees.Tree8
public import LeanSphincsFv.Body.Trees.Tree9
public import LeanSphincsFv.Body.Trees.Tree10
public import LeanSphincsFv.Body.Trees.Tree11
public import LeanSphincsFv.Body.Trees.Tree12
public import LeanSphincsFv.Body.Trees.Tree13
public import LeanSphincsFv.Body.Trees.Tree14
public import LeanSphincsFv.Body.Trees.Tree15
public import LeanSphincsFv.Body.Trees.Tree16

/-!
# The 17 FORS trees, one after the other

- From the digest, the trees store their 17 roots from 0x8a, each after the one before it.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- Tree `c`, for any of the 17 trees. -/
theorem forsTree_of_lt (hfork : .shapella ≤ fork) {c : Nat} (hc : c < 17) {R : ByteArray}
    {gas : Nat} (hR : R.size = 20 * c) (hgas : forsGas message c ≤ gas) :
    Hoare fork (Known CODE message (Layout.forsTree c) (forsStack message) (forsSize c)
        ((0, P10 (pRaw message)) :: forsFacts message R) gas state substate returnData)
      (Known CODE message (Layout.forsTree (c + 1)) (forsStack message) (forsSize (c + 1))
        ((0, P10 (pRaw message)) :: forsFacts message (R ++ top20 (forsRootW message c)))
        (gas - forsGas message c) state substate returnData) := by
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 ∨ c = 16) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forsTree0 hfork hR hgas
  · exact forsTree1 hfork hR hgas
  · exact forsTree2 hfork hR hgas
  · exact forsTree3 hfork hR hgas
  · exact forsTree4 hfork hR hgas
  · exact forsTree5 hfork hR hgas
  · exact forsTree6 hfork hR hgas
  · exact forsTree7 hfork hR hgas
  · exact forsTree8 hfork hR hgas
  · exact forsTree9 hfork hR hgas
  · exact forsTree10 hfork hR hgas
  · exact forsTree11 hfork hR hgas
  · exact forsTree12 hfork hR hgas
  · exact forsTree13 hfork hR hgas
  · exact forsTree14 hfork hR hgas
  · exact forsTree15 hfork hR hgas
  · exact forsTree16 hfork hR hgas

/-- The gas of the first `n` trees. -/
def forsGasSum (message : Message fork) : Nat → Nat
  | 0 => 0
  | n + 1 => forsGasSum message n + forsGas message n

/-- **The first `n` trees.** From tree 0, the code stores the roots of the first `n` trees. -/
theorem forsTrees (hfork : .shapella ≤ fork) :
    ∀ n, n ≤ 17 → ∀ gas, forsGasSum message n ≤ gas →
      Hoare fork (Known CODE message (Layout.forsTree 0) (forsStack message) (forsSize 0)
          ((0, P10 (pRaw message)) :: forsFacts message (forsRoots message 0)) gas state substate
          returnData)
        (Known CODE message (Layout.forsTree n) (forsStack message) (forsSize n)
          ((0, P10 (pRaw message)) :: forsFacts message (forsRoots message n))
          (gas - forsGasSum message n) state substate returnData)
  | 0, _, _, _ => Triple.of_imp fun _ h => h
  | n + 1, hn, gas, hg => by
    have ih := forsTrees hfork n (by omega) gas (by simp only [forsGasSum] at hg; omega)
    refine Triple.seq ih ?_
    refine (forsTree_of_lt hfork (c := n) (by omega) (size_forsRoots message n)
      (by simp only [forsGasSum] at hg; omega)).consequence (fun _ h => h) fun _ h => ?_
    exact Known.gas_eq (by simp only [forsGasSum]; omega) h

/-- The facts at the end of the digest give the facts of tree 0. -/
theorem forsStart {evm : Evm fork Nat} {gas : Nat}
    (h : Known CODE message (Layout.forsTree 0) (forsStack message) 0xa0
      [(0x6a, wordBytes (rootsAdrsW message)), (0x60, P10 (pRaw message)),
        (0, wordBytes (pRaw message))] gas state substate returnData evm) :
    Known CODE message (Layout.forsTree 0) (forsStack message) (forsSize 0)
      ((0, P10 (pRaw message)) :: forsFacts message (forsRoots message 0)) gas state substate
      returnData evm := by
  have h1 := h.read (start := 0) (offset := 0) (length := 10) (by evm_fact)
    (by rw [size_wordBytes]; omega)
  have h2 := known_addEmpty (s := 0x8a) h1 (by omega)
  refine h2.mono fun f hf => ?_
  simp only [forsFacts, forsRoots, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_self
  · evm_fact
  · evm_fact

end LeanSphincsFv
