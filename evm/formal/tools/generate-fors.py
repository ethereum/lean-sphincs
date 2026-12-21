#!/usr/bin/env python3
"""Write the proofs of the 17 FORS trees, one file each.

Each tree is one copy of `%fors_tree` in `evm/asm/main.eas`; the files differ only in the tree, its
push widths and the growth of memory, so this script writes them, and `--check` fails if one
differs.
"""

import argparse
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FORS = ROOT / "LeanSphincsFv/Body/Trees"

SIZES = [0xA0, 0xC0, 0xC0, 0xE0, 0x100, 0x100, 0x120, 0x140, 0x140, 0x160, 0x160, 0x180,
         0x1A0, 0x1A0, 0x1C0, 0x1E0, 0x1E0, 0x200]

TEMPLATE = """\
module

public import LeanSphincsFv.Body.Levels.Fors{c}
public import LeanSphincsFv.Body.Fors

/-!
# FORS tree {c}

`tools/generate-fors.py` writes this file.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {{fork : Fork}} {{message : Message fork}} {{state : TransactionState}} {{substate : Substate}}
  {{returnData : ByteArray}}

set_option maxHeartbeats 10000000 in
/-- The index and the opened secret of tree {c}. -/
theorem forsHead{c} (hfork : .shapella ≤ fork) {{base hm P : U256}} {{S : List U256}}
    {{F : List (Nat × ByteArray)}} {{size gas : Nat}} (hsize : 0x60 ≤ size) (hS : S.length ≤ 16)
    (hF : ∀ f ∈ F, Apart 10 84 f = true) (hgas : headGas {c} ≤ gas) :
    Hoare fork (Known CODE message (Layout.forsTree {c}) (base :: hm :: S) size ((0, P10 P) :: F) gas
        state substate returnData)
      (Known CODE message (Layout.forsLevel {c} 0)
        (forsLeafW message.calldata P base hm {c} :: forsT hm {c} :: base :: hm :: S) size
        ((0, P10 P) :: F) (gas - headGas {c}) state substate returnData) := by
  rw [show headGas {c} = {head} from rfl] at hgas ⊢
  sp_layout
  iterate 19 sp_stepK
  rw [flatMap_head hF]
  exact Triple.of_imp fun _ h => h.mono mem_cons2

set_option maxHeartbeats 10000000 in
/-- The top level of tree {c}, and the store of its root after the roots of the trees before it. -/
theorem forsTop{c} (hfork : .shapella ≤ fork) {{h t base hm P ra : U256}} {{S : List U256}}
    {{R : ByteArray}} {{gas : Nat}} (hR : R.size = {rsize}) (hS : S.length ≤ 16)
    (hgas : topGas {c} t ≤ gas) :
    Hoare fork (Known CODE message (Layout.forsTop {c}) (h :: t :: base :: hm :: S) (forsSize {c})
        ((0, P10 P) :: [(0x8a, R), (0x6a, wordBytes ra), (0x60, P10 P)]) gas state substate
        returnData)
      (Known CODE message (Layout.forsTree {c1}) (base :: hm :: S) (forsSize {c1})
        ((0, P10 P) :: [(0x8a, R ++ top20 (lastW message.calldata P
          (bitwiseOr (BitVec.ofNat 256 (10 * 2 ^ 32 + {c})) base) (0x16c + 220 * {c} + 180) t h)),
          (0x6a, wordBytes ra), (0x60, P10 P)]) (gas - topGas {c} t) state substate returnData) := by
  by_cases hb : bitwiseAnd t 1#256 = 0
  · rw [lastW_of_zero hb, show topGas {c} t = {top0} by rw [topGas, ite_eq_left hb]; rfl] at *
    sp_layout [forsSize]
    iterate 24 sp_stepK [hR]
    simp only [Nat.reduceAdd, Nat.reduceLeDiff, decide_true, ↓reduceIte, List.cons_append,
      List.nil_append]
    refine Triple.of_imp fun _ h => (Known.append_top20 (s := 0x8a) h (by rw [hR]; evm_fact)
      (by evm_fact)).mono fun f hf => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> evm_fact
  · rw [lastW_of_ne hb, show topGas {c} t = {top1} by rw [topGas, ite_eq_right hb]; rfl] at *
    sp_layout [forsSize]
    iterate 23 sp_stepK [hR]
    simp only [Nat.reduceAdd, Nat.reduceLeDiff, decide_true, ↓reduceIte, List.cons_append,
      List.nil_append]
    refine Triple.of_imp fun _ h => (Known.append_top20 (s := 0x8a) h (by rw [hR]; evm_fact)
      (by evm_fact)).mono fun f hf => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> evm_fact

/-- **FORS tree {c}.** From its first byte, the tree appends its root to the roots before it. -/
theorem forsTree{c} (hfork : .shapella ≤ fork) {{R : ByteArray}} {{gas : Nat}} (hR : R.size = {rsize})
    (hgas : forsGas message {c} ≤ gas) :
    Hoare fork (Known CODE message (Layout.forsTree {c}) (forsStack message) (forsSize {c})
        ((0, P10 (pRaw message)) :: forsFacts message R) gas state substate returnData)
      (Known CODE message (Layout.forsTree {c1}) (forsStack message) (forsSize {c1})
        ((0, P10 (pRaw message)) :: forsFacts message (R ++ top20 (forsRootW message {c})))
        (gas - forsGas message {c}) state substate returnData) := by
  have hc := climbGas_le (forsT (hmsgW message) {c}) 9
  have hc' := climbGas_ge (forsT (hmsgW message) {c}) 9
  have ht := topGas_bounds {c} (shrN 9 (forsT (hmsgW message) {c}))
  unfold forsGas at hgas ⊢
  refine Triple.seq (forsHead{c} hfork (by simp only [forsSize]; omega) (by simp)
    (apart_forsFacts message R) (by omega)) ?_
  rw [show headGas {c} = {head} from rfl] at hgas ⊢
  refine Triple.seq (climb (pc := fun z => Layout.forsLevel {c} z) (N := 9)
    (off := 0x16c + 220 * {c}) (fun z => by simp only [Layout.forsLevel]; omega)
    (fun z hz h t g hg => forsLevels{c} hfork hz (by simp only [forsSize]; omega) (by simp)
      (apart_forsFacts message R) hg) _ _ 9 le_rfl _ (by omega)) ?_
  rw [show Layout.forsLevel {c} 9 = Layout.forsTop {c} by decide]
  exact (forsTop{c} hfork hR (by simp) (by omega)).consequence (fun _ h => h)
    fun _ h => Known.gas_eq (by omega) h

end LeanSphincsFv
"""


def outputs() -> dict[Path, str]:
    files = {}
    for c in range(17):
        grow = 3 * ((SIZES[c + 1] - SIZES[c]) // 32)
        files[FORS / f"Tree{c}.lean"] = TEMPLATE.format(
            c=c,
            c1=c + 1,
            head=94 if c == 0 else 95,
            rsize=20 * c,
            top0=120 + grow,
            top1=117 + grow,
        )
    return files


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail if a file is stale")
    args = parser.parse_args()
    stale = False
    for path, text in outputs().items():
        if not args.check:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        elif not path.exists() or path.read_text() != text:
            print(f"{path} is not generated", file=sys.stderr)
            stale = True
    return 1 if stale else 0


if __name__ == "__main__":
    sys.exit(main())
