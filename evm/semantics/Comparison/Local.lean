module

public import Witness
public import Proof.Evm.SmallStep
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

open SmallStep

/-- The block certificate cannot jump to the interior of `target`, but the
instruction interpreter reaches it at PC 4 and returns at PC 7. -/
theorem interior_jump (H : Spec.Hashes Id) (c : Input) :
    Exec code H c (start gas) (.ret []) := by
  refine .next (s' := ⟨2,[4],zero,0,997⟩) rfl ?_
  refine .next (s' := ⟨4,[],zero,0,989⟩) rfl ?_
  refine .next (s' := ⟨5,[],zero,0,988⟩) rfl ?_
  refine .next (s' := ⟨6,[0],zero,0,986⟩) rfl ?_
  refine .next (s' := ⟨7,[0,0],zero,0,984⟩) rfl ?_
  exact .halt rfl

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

private theorem push_imm {raw : Spec.Bytes} {pc : Nat} (op : opAt raw pc = 95) :
    immAt raw pc = 0 := by
  rw [immAt, op, show width 95 = 0 from rfl]
  simp [slice, Spec.toNat]

private theorem run_pairs (H : Spec.Hashes Id) (c : Input) (raw : Spec.Bytes) (n pc : Nat)
    (loc : raw.drop pc = (pairs n).flatMap Op.encode ++ [243,254]) :
    Exec raw H c ⟨pc,[],zero,0,4*n+4⟩ (.ret []) := by
  induction n generalizing pc with
  | zero =>
    change raw.drop pc = [95,95,243,254] at loc
    refine .next (s' := ⟨pc+1,[0],zero,0,2⟩) ?_ (.next (s' := ⟨pc+1+1,[0,0],zero,0,0⟩) ?_ (.halt ?_))
    · have k : opAt raw pc = 95 := by rw [opAt, loc]; rfl
      simp only [exec1, k, push_imm k]; rfl
    · have k : opAt raw (pc+1) = 95 := by rw [opAt, ← List.drop_drop, loc]; rfl
      simp only [exec1, k, push_imm k]; rfl
    · simp only [exec1, opAt, ← List.drop_drop, loc]; rfl
  | succ n ih =>
    change raw.drop pc = 95 :: 80 :: ((pairs n).flatMap Op.encode ++ [243,254]) at loc
    refine .next (s' := ⟨pc+1,[0],zero,0,4*n+6⟩) ?_ (.next ?_ (ih (pc+1+1) ?_))
    · have k : opAt raw pc = 95 := by rw [opAt, loc]; rfl
      rw [show 4*(n+1)+4 = 4*n+6+2 by omega]
      simp only [exec1, k, push_imm k]; rfl
    · simp only [exec1, immAt, opAt, ← List.drop_drop, loc]
      rfl
    · rw [← List.drop_drop, ← List.drop_drop, loc]; rfl

/-- Arbitrarily long PUSH0/POP sequences peak at two words, including
those for which `depth_rejects` rules out any block certificate. -/
theorem depth_exec (H : Spec.Hashes Id) (c : Input) (n : Nat) :
    Exec ((straight n).flatMap (fun s => s.block.encode)) H c (start (4*n+4)) (.ret []) := by
  apply run_pairs H c _ n 0
  simp [straight, stop, Block.encode]

end Depth
end Comparison
