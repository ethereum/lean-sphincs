module

public import Proof.Geas.Run

@[expose] public section
namespace leanSphincs.Evm.Geas.Hypertree

/-- From the thirteenth level the index fits a byte, saving four code bytes. -/
def levelPc (start i : ℕ) := start + 40 * min i 12 + 36 * (i - 12)

def branchOps (pos pc : ℕ) : List Op :=
  [⟨97,324+pos⟩, ⟨53,0⟩, ⟨96,1⟩, ⟨131,0⟩, ⟨22,0⟩, ⟨97,pc+13⟩]

def fullOps (j : ℕ) : List Op :=
  [⟨91,0⟩, ⟨96,42⟩, ⟨82,0⟩, ⟨96,62⟩, ⟨82,0⟩, ⟨96,1⟩, ⟨28,0⟩, ⟨129,0⟩,
   ⟨100,j * 2^32⟩, ⟨23,0⟩, ⟨129,0⟩, ⟨23,0⟩, ⟨96,10⟩, ⟨82,0⟩, ⟨96,82⟩, ⟨95,0⟩, ⟨32,0⟩]

def byteOps (j : ℕ) : List Op :=
  [⟨91,0⟩, ⟨96,42⟩, ⟨82,0⟩, ⟨96,62⟩, ⟨82,0⟩, ⟨96,1⟩, ⟨28,0⟩, ⟨96,j⟩,
   ⟨96,37⟩, ⟨83,0⟩, ⟨128,0⟩, ⟨96,41⟩, ⟨83,0⟩, ⟨96,82⟩, ⟨95,0⟩, ⟨32,0⟩]

def rootOps (j : ℕ) : List Op :=
  [⟨91,0⟩, ⟨96,42⟩, ⟨82,0⟩, ⟨96,62⟩, ⟨82,0⟩, ⟨80,0⟩, ⟨100,j * 2^32⟩, ⟨23,0⟩,
   ⟨96,10⟩, ⟨82,0⟩, ⟨96,82⟩, ⟨95,0⟩, ⟨32,0⟩]

def Layout (off height start stop : ℕ) : Prop :=
  ∀ i : Fin height,
    let pc := levelPc start i.val
    let j := i.val + 1
    lookup pc = some ⟨branchOps (off + 20*i.val) pc, 87, pc+12⟩ ∧
    lookup (pc+12) = some ⟨[⟨144,0⟩], 0, pc+13⟩ ∧
    lookup (pc+13) = some (if j = height then ⟨rootOps j, 0, stop⟩
      else ⟨if j ≤ 12 then fullOps j else byteOps j, 0, levelPc start j⟩) ∧
    pc+13 < 65536

theorem layout₀ : Layout 4564 5 0x19a6 0x1a69 := by unfold Layout; decide +kernel
theorem layout₁ : Layout 5468 5 0x1ab5 0x1b78 := by unfold Layout; decide +kernel
theorem layout₂ : Layout 6372 20 0x1bb5 0x1eb4 := by unfold Layout; decide +kernel

end leanSphincs.Evm.Geas.Hypertree
