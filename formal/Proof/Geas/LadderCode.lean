module

public import Proof.Geas.Hot

@[expose] public section
namespace leanSphincs.Evm.Geas.Ladder

/-- The PC opcode used by chain `i`. Stores of outputs 6 through 39 use PUSH2. -/
def origin (i : ℕ) := 0x1fc2 + 171*i + (i-6)

def start (i : ℕ) := origin i - (if i = 0 then 10 else 15)

def delta (j : ℕ) := if j = 0 then 3 else 2 + 10*j

def rung (i j : ℕ) := origin i + delta j

def enterOps (i : ℕ) : List Op :=
  (if i = 0 then [] else [⟨96,i⟩, ⟨96,37⟩, ⟨83,0⟩]) ++
  [⟨97,960+20*i⟩, ⟨81,0⟩, ⟨129,0⟩, ⟨if i%2 = 0 then 135 else 134,0⟩,
   ⟨96,12+i/2⟩, ⟨26,0⟩, ⟨26,0⟩, ⟨88,origin i⟩, ⟨1,0⟩]

def hashOps (j : ℕ) : List Op :=
  [⟨91,0⟩, if j = 0 then ⟨95,0⟩ else ⟨96,j⟩, ⟨133,0⟩, ⟨83,0⟩,
   ⟨131,0⟩, ⟨82,0⟩, ⟨129,0⟩, ⟨95,0⟩, ⟨32,0⟩]

def exitOps (i : ℕ) : List Op :=
  [⟨91,0⟩, ⟨if i < 6 then 96 else 97,138+20*i⟩, ⟨82,0⟩]

theorem fetch_enter (i : ℕ) (hi : i < 40) :
    lookup (start i) = some ⟨enterOps i, 86, rung i 0⟩ :=
  (show ∀ k : Fin 40, lookup (start k) = some ⟨enterOps k, 86, rung k 0⟩ by
    decide +kernel) ⟨i,hi⟩

theorem fetch_hash (i j : ℕ) (hi : i < 40) (hj : j < 15) :
    lookup (rung i j) = some ⟨hashOps j, 0, rung i (j+1)⟩ :=
  (show ∀ k : Fin 40, ∀ n : Fin 15,
      lookup (rung k n) = some ⟨hashOps n, 0, rung k (n.val+1)⟩ by
    decide +kernel) ⟨i,hi⟩ ⟨j,hj⟩

theorem fetch_exit (i : ℕ) (hi : i < 40) :
    lookup (rung i 15) = some ⟨exitOps i, 0, start (i+1)⟩ :=
  (show ∀ k : Fin 40, lookup (rung k 15) = some ⟨exitOps k, 0, start (k.val+1)⟩ by
    decide +kernel) ⟨i,hi⟩

theorem valid (i j : ℕ) (hi : i < 40) (hj : j < 16) : target (rung i j) = true := by
  unfold target
  by_cases h : j < 15
  · rw [fetch_hash i j hi h]; rfl
  · rw [show j = 15 by omega, fetch_exit i hi]; rfl

end leanSphincs.Evm.Geas.Ladder
