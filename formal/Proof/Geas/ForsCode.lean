module

public import Proof.Geas.Bases

@[expose] public section
namespace leanSphincs.Evm.Geas.Fors

/-- Each opening starts with a leaf hash. The first omits the mask and tree bits,
and from tree six on the output slot requires PUSH2. -/
def start (i : ℕ) := if i = 0 then 0x137 else 0x29c + 365*(i-1) + (i-6)
def pc (i z : ℕ) := start i + (if i = 0 then 21 else 29) + 33*z
def off (i : ℕ) := 20 + 220*i
def sibling (i z : ℕ) := off i + 20 + 20*z
def slot (i : ℕ) := 138 + 20*i

def leafOps (i : ℕ) : List Op :=
  [⟨138,0⟩, ⟨96,246-10*i⟩, ⟨28,0⟩] ++
  (if i = 0 then [] else [⟨97,1023⟩, ⟨22,0⟩, ⟨97,1024*i⟩, ⟨23,0⟩]) ++
  [⟨97,324 + off i⟩, ⟨53,0⟩, ⟨96,42⟩, ⟨82,0⟩, ⟨128,0⟩, ⟨139,0⟩, ⟨23,0⟩,
   ⟨96,10⟩, ⟨82,0⟩, ⟨96,62⟩, ⟨95,0⟩, ⟨32,0⟩]

def branchOps (src dst : ℕ) : List Op :=
  [⟨97,src⟩, ⟨53,0⟩, ⟨96,1⟩, ⟨131,0⟩, ⟨22,0⟩, ⟨97,dst⟩]

def pairOps : List Op := [⟨91,0⟩, ⟨96,42⟩, ⟨82,0⟩, ⟨96,62⟩, ⟨82,0⟩]

def hashOps : List Op := [⟨23,0⟩, ⟨96,10⟩, ⟨82,0⟩, ⟨96,82⟩, ⟨95,0⟩, ⟨32,0⟩]

def levelOps (z : ℕ) : List Op :=
  pairOps ++ [⟨96,1⟩, ⟨28,0⟩, ⟨128,0⟩, ⟨138-z,0⟩] ++ hashOps

def rootOps (i : ℕ) : List Op :=
  pairOps ++ [⟨80,0⟩, ⟨137,0⟩, ⟨100,42949672960+i⟩] ++ hashOps ++
  [⟨if i < 6 then 96 else 97,slot i⟩, ⟨82,0⟩]

theorem leaf_fetch : ∀ i : Fin 17,
    lookup (start i) = some ⟨leafOps i, 0, pc i 0⟩ := by decide +kernel

theorem branch_fetch : ∀ i : Fin 17, ∀ z : Fin 10,
    lookup (pc i z) = some ⟨branchOps (324 + sibling i z) (pc i z + 13), 87, pc i z + 12⟩ := by
  decide +kernel

theorem swap_fetch : ∀ i : Fin 17, ∀ z : Fin 10,
    lookup (pc i z + 12) = some ⟨[⟨144,0⟩], 0, pc i z + 13⟩ := by decide +kernel

theorem level_fetch : ∀ i : Fin 17, ∀ z : Fin 9,
    lookup (pc i z + 13) = some ⟨levelOps z, 0, pc i (z.val+1)⟩ := by decide +kernel

theorem root_fetch : ∀ i : Fin 17,
    lookup (pc i 9 + 13) = some ⟨rootOps i, 0, start (i.val+1)⟩ := by decide +kernel

end leanSphincs.Evm.Geas.Fors
