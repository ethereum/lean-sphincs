#!/usr/bin/env python3
"""Write the proofs of the Merkle levels of the FORS trees and of the paths, one file each.

Every level is one copy of `%merkle_level` in `evm/asm/main.eas`; the files differ only in the
tree or path, so this script writes them, and `--check` fails if one differs.
"""

import argparse
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEVELS = ROOT / "LeanSphincsFv/Body/Levels"

HEADER = """\
module

public import LeanSphincsFv.Body.Level

/-!
# {title}

`tools/generate-levels.py` writes this file.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

variable {{fork : Fork}} {{message : Message fork}} {{state : TransactionState}} {{substate : Substate}}
  {{returnData : ByteArray}}

set_option maxHeartbeats 40000000 in
"""

BODY = """\
/-- {doc} -/
theorem {name} (hfork : .shapella ≤ fork) {{z : Nat}} (hz : z < {count}) {{h t base P : U256}}
    {{S : List U256}} {{F : List (Nat × ByteArray)}} {{size gas : Nat}} (hsize : 0x60 ≤ size)
    (hS : S.length ≤ 16) (hF : ∀ f ∈ F, Apart 10 84 f = true) (hgas : 124 ≤ gas) :
    Hoare fork (Known CODE message ({pc}) (h :: t :: base :: S) size
        ((0, P10 P) :: F) gas state substate returnData)
      (Known CODE message ({pc} + 40)
        (levelW message.calldata P base (z + 1) ({off} + 20 * z) t h ::
          bitwiseShr 1#256 t :: base :: S) size ((0, P10 P) :: F) (gas - levelGas t) state
        substate returnData) := by
  rcases (by omega : {cases}) with
    {pats} <;>
  · sp_layout
    level_steps

end LeanSphincsFv
"""


def render(title: str, doc: str, name: str, count: int, pc: str, off: str) -> str:
    cases = " ∨ ".join(f"z = {z}" for z in range(count))
    pats = " | ".join("rfl" for _ in range(count))
    return HEADER.format(title=title) + BODY.format(
        doc=doc, name=name, count=count, pc=pc, off=off, cases=cases, pats=pats
    )


def outputs() -> dict[Path, str]:
    files = {}
    for c in range(17):
        files[LEVELS / f"Fors{c}.lean"] = render(
            f"The levels of FORS tree {c}",
            f"The levels of heights 1 to 9 of FORS tree {c}.",
            f"forsLevels{c}",
            9,
            f"Layout.forsLevel {c} z",
            f"0x16c + 220 * {c}",
        )
    # The paths of the three layers: their heights and the offsets of their siblings.
    for layer, (height, off) in enumerate([(5, 0x1318), (5, 0x16a0), (20, 0x1a28)]):
        files[LEVELS / f"Path{layer}.lean"] = render(
            f"The levels of the path of layer {layer}",
            f"The levels of heights 1 to {height - 1} of the path of layer {layer}.",
            f"pathLevels{layer}",
            height - 1,
            f"Layout.pathStart {layer} + 40 * z",
            f"0x{off:x}",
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
