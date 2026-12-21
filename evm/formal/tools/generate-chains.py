#!/usr/bin/env python3
"""Write the proofs of the 40 chain calls of the one-time key subroutine, five to a file.

Each chain is one copy of `%wots_even` or `%wots_odd` in `evm/asm/main.eas`; the proofs differ only
in the chain, so this script writes them, and `--check` fails if one differs. The last chain of
the first one-time key grows memory; its two shapes are proved in `Body/Wots.lean`.
"""

import argparse
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SITES = ROOT / "LeanSphincsFv/Body/Sites"

HEADER = """\
module

public import LeanSphincsFv.Body.Chains

/-!
# Chains {first} to {last} of a one-time key

`tools/generate-chains.py` writes this file.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {{fork : Fork}} {{message : Message fork}} {{state : TransactionState}} {{substate : Substate}}
  {{returnData : ByteArray}}
"""

SITE = """
set_option maxHeartbeats 40000000 in
/-- Chain {i}: its digit is byte {k} of the {which} nibbles. -/
theorem chainSite{i} (hfork : .shapella ≤ fork) {{lo hi ret P kp pkA : U256}} {{S : List U256}}
    {{E : ByteArray}} {{off : Nat}} {{G : List (Nat × ByteArray)}} {{size gas : Nat}}
    (hE : E.size = {esize}) (hsize : 0x6e0 ≤ size) (hG : ∀ f ∈ G, 0x6e0 ≤ f.1)
    (hS : S.length ≤ 16) (hd : digitAt {x} {k} < 16)
    (hgas : siteGas {i} (digitAt {x} {k}) ≤ gas) :
    Hoare fork (Known CODE message (Layout.chainSite {i}) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off E G) gas state substate returnData)
      (Known CODE message (Layout.chainSite {i1}) (lo :: hi :: ret :: S) size
        (chainFacts message.calldata P kp pkA off (E ++ top20 (ladderW P (chainAdrs kp {i})
          (digitAt {x} {k}) (loadWord ⟨(bufferRead message.calldata ({voff}) 32).toArray⟩ 0 32))) G)
        (gas - siteGas {i} (digitAt {x} {k})) state substate returnData) := by
  unfold siteGas at hgas ⊢
  simp only [{ite}] at hgas ⊢
  sp_layout
  iterate 11 sp_stepK [hE]
  rw [flatMap_high hG (by omega)]
  have hg : getByte ({byte}#256) {x} = BitVec.ofNat 256 (digitAt {x} {k}) := by
    simp only [digitAt, Nat.reduceAdd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hg]
  refine Triple.seq (Triple.of_imp fun _ h => Known.chainAdrs h) ?_
  refine Triple.seq (ladder hfork hd (size_chainAdrs kp {i}) (apart_chainFacts hG)
    (by omega) (by simp; omega) (valid_dest (by decide)) (by omega)) ?_
  simp only [BitVec.reduceToNat]
  iterate 3 sp_stepK [hE]
  simp only [Nat.reduceAdd, Nat.reduceLeDiff, decide_true, ↓reduceIte, List.cons_append,
    List.nil_append]
  rw [flatMap_high hG (by omega)]
  refine Triple.of_imp fun _ h => (Known.append_top20 (s := 0x8a) h (by rw [hE]; evm_fact)
    (by evm_fact)).mono fun f hf => ?_
  simp only [List.mem_cons] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hf
  iterate 7 evm_fact
  iterate 10 apply List.mem_cons_of_mem
  exact hf
"""


def outputs() -> dict[Path, str]:
    files = {}
    for g in range(8):
        text = HEADER.format(first=5 * g, last=5 * g + 4)
        for i in range(5 * g, 5 * g + 5):
            if i == 39:
                continue
            k = i // 2
            x = "hi" if i % 2 == 0 else "lo"
            text += SITE.format(
                i=i,
                i1=i + 1,
                k=k,
                which="high" if i % 2 == 0 else "low",
                x=x,
                byte=12 + k,
                esize=20 * i,
                voff="off" if i == 0 else f"off + {20 * i}",
                ite="↓reduceIte" if i == 0 else "Nat.reduceEqDiff, ↓reduceIte",
            )
        text += "\nend LeanSphincsFv\n"
        files[SITES / f"Sites{g}.lean"] = text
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
