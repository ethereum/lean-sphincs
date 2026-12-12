module

public import Proof.Evm.Frame
public import Proof.Evm.Bytes
import Std.Tactic.BVDecide

@[expose] public section
namespace leanSphincs.Evm
open Spec

/-- Right-pad a short big-endian field to the width of a bytes32 argument. -/
def padded (bs : Bytes) (k : ℕ) := word (bs ++ List.replicate k 0)

def call (pk m sig : Bytes) : Input :=
  abi sig (padded (pk.take 20) 12) (padded (pk.drop 20) 12)
    (word (m.take 32)) (padded (m.drop 32) 24)

private theorem zeros (bs : Bytes) (k : ℕ) :
    toNat (bs ++ List.replicate k 0) = toNat bs * 256^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, toNat_snoc, ih, pow_succ]
    simp [Nat.mul_comm, Nat.mul_assoc]

private theorem padded_eq (bs : Bytes) (k : ℕ) : padded bs k = word bs <<< (8*k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [padded, word, BitVec.toNat_ofNat, zeros, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.mod_mul_mod, pow_mul]
  norm_num

theorem padded20 (bs : Bytes) (h : bs.length = 20) :
    padded bs 12 <<< 160 = 0 ∧ high (padded bs 12) = bs := by
  constructor
  · rw [padded_eq]
    generalize word bs = x
    bv_decide
  · rw [high, padded, bytes_word _ (by simp [h]), ← h, List.take_left]

theorem padded8 (bs : Bytes) (h : bs.length = 8) :
    padded bs 24 <<< 64 = 0 ∧ (bytes (padded bs 24)).take 8 = bs := by
  constructor
  · rw [padded_eq]
    generalize word bs = x
    bv_decide
  · rw [padded, bytes_word _ (by simp [h]), ← h, List.take_left]

end leanSphincs.Evm
