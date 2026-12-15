module

public import Proof.Evm.Packed

@[expose] public section
namespace leanSphincs.Evm

/-- The comparison path, the unrolled hashes, and the jump back, by WOTS digit. -/
def linkCost (d : ℕ) : ℕ :=
  1053 - 62*d - [0,0,0,1,0,1,19,23,24,24,25,23,24,42,47,48].getD d 0

/-- A supporting line tight at digits 5 and 12. This bounds all distributions,
not just the signatures sampled by the gas benchmark. -/
theorem linkCost_bound (x : ℕ) (h : x < 16) : 7 * linkCost x + 457*x ≤ 7479 := by
  exact (show ∀ i : Fin 16, 7 * linkCost i + 457*i.val ≤ 7479 by decide +kernel) ⟨x,h⟩

theorem nibble_lt (d : Wd) (i : ℕ) : nibble d i < 16 := by
  rw [nibble, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.div_lt_iff_lt_mul (by positivity)]
  exact (d <<< (4*i)).isLt

theorem linkCost_sum (d : Wd) (hit : packed d = 375) :
    ((List.range 40).map fun i => linkCost (nibble d i)).sum ≤ 18255 := by
  have bound (l : List ℕ) :
      7 * (l.map fun i => linkCost (nibble d i)).sum + 457 * (l.map (nibble d)).sum ≤ 7479*l.length := by
    induction l with
    | nil => simp
    | cons i is ih =>
      have := linkCost_bound _ (nibble_lt d i)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have h := bound (List.range 40)
  rw [(packed_eq d).mp hit, List.length_range] at h
  omega

/-- Tight for a checksum-valid digit word (15 fives and 25 twelves).
This is not a claim that a signature realizes that word in every layer. -/
theorem linkCost_attained : ∃ d : Wd, packed d = 375 ∧
    ((List.range 40).map fun i => linkCost (nibble d i)).sum = 18255 := by
  refine ⟨0x555555555555555ccccccccccccccccccccccccc000000000000000000000000, ?_⟩
  decide +kernel

end leanSphincs.Evm
