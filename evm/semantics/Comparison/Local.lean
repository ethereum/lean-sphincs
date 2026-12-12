module

public import Witness
public import Proof.Evm.Execution
public import Proof.Evm.Concrete

@[expose] public section
namespace Comparison
open leanSphincs leanSphincs.Evm

def entry : Block := ⟨[⟨0x60,4⟩], 0x56⟩
def target : Block := ⟨[⟨0x5f,0⟩, ⟨0x5b,0⟩, ⟨0x5f,0⟩, ⟨0x5f,0⟩], 0xf3⟩
def stop : Segment := ⟨⟨[], 0xfe⟩, 1, rfl⟩

/-- Split after the unconditional jump and the return, as in `evm/runtime.py`. -/
def segments : List Segment := [⟨entry, 3, rfl⟩, ⟨target, 5, rfl⟩, stop]

theorem encoded : Encodes segments code := ⟨by decide, rfl, [], rfl⟩

set_option maxRecDepth 4096 in
/-- The deployed image has no interior JUMPDEST. The witness refutes a general
converse, not correctness of the deployed verifier. -/
theorem verifier_destinations : image.all (fun s =>
    s.block.ops.tail.all (fun o => o.tag != 0x5b)) = true := by decide +kernel

namespace Depth

/-- A separate obstruction that does not involve jump destinations. -/
def pairs : Nat → List Op
  | 0 => [⟨95,0⟩, ⟨95,0⟩]
  | n+1 => ⟨95,0⟩ :: ⟨80,0⟩ :: pairs n

theorem pairs_length (n : Nat) : (pairs n).length = 2*n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pairs, List.length_cons, ih]; omega

theorem pairs_run (H : Spec.Hashes Id) (c : Input) (n cost : Nat) :
    (pairs n).foldlM (step H c) (State.mk [] zero cost 0) =
      some (State.mk [0,0] zero (cost + 4*n + 4) 0) := by
  induction n generalizing cost with
  | zero => rfl
  | succ n ih =>
    rw [show cost + 4*(n+1) + 4 = (cost+4) + 4*n + 4 by omega]
    exact ih (cost+4)

def straight (n : Nat) : List Segment :=
  [⟨⟨pairs n, 243⟩, _, rfl⟩, stop]

theorem depth_rejects (H : Spec.Hashes Id) (c : Input) (n g : Nat) (out : Spec.Bytes)
    (hn : 512 ≤ n) : ¬ Returns (straight n) H c g out := by
  rintro ⟨_, _, _, h⟩
  cases h with
  | jump b _ _ _ _ | branch b _ _ _ _ | ret b _ _ _ _ =>
    have hb := Option.some.inj ((show assemble (straight n) 0 = some ⟨pairs n,243⟩ from rfl).symm.trans b.fetch)
    have d := b.depth
    rw [← hb] at d
    change 0 + (pairs n).length ≤ 1024 at d
    rw [pairs_length] at d
    omega

end Depth
end Comparison
