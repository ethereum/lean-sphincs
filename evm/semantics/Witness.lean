module

@[expose] public section
namespace Comparison

/-- PUSH1 4; JUMP; PUSH0 (skipped); JUMPDEST; PUSH0; PUSH0; RETURN; INVALID. -/
def code : List UInt8 := [0x60, 4, 0x56, 0x5f, 0x5b, 0x5f, 0x5f, 0xf3, 0xfe]

def gas : Nat := 1000

/-- An observation is the return data of a zero-value call with empty calldata. -/
abbrev Observation := List UInt8 → Nat → List UInt8 → Prop

def accepts (sem : Observation) : Prop := sem code gas []

end Comparison
