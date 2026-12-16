module

public import Proof.Geas.ForsEdges
import Proof.Evm.Reduction

@[expose] public section
namespace leanSphincs.Evm.Geas
open Spec

namespace Fors

private theorem climb (H : Hashes Id) (c : Input) (sig : Bytes) (hc : Data c sig)
    (m : Mem) (p a d : Wd) (seed : Seed m p) (xs : List Wd) (room : xs.length ≤ 10)
    (i : ℕ) (hi : i < 17) (z : ℕ) (hz : z ≤ 9) :
    let t := forsIndex d i
    ∃ u : Mem, Steps H c (start i) (bases a ++ d :: xs) m
      (pc i z) (node H sig p a t i z :: (t >>> z) :: (bases a ++ d :: xs)) u
      (leafCost i + 118*z) ∧ Keep m u p := by
  induction z with
  | zero =>
    dsimp only
    rw [BitVec.ushiftRight_zero]
    exact begin_tree H c sig hc m p a d seed xs room i hi
  | succ z ih =>
    obtain ⟨u, pathRun, kept⟩ := ih (by omega)
    obtain ⟨v, next, kept'⟩ := level H c sig hc u p a (forsIndex d i) kept.1 (d :: xs)
      (by rw [List.length_cons]; omega) i z hi (by omega)
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ⟨v, pathRun.trans next, kept'.1, fun n => (kept'.2 n).trans (kept.2 n)⟩

private def root (H : Hashes Id) (sig : Bytes) (p a d : Wd) (i : ℕ) :=
  opening H sig p a (forsIndex d i) (off i)

/-- Bytes accumulated just before opening tree `i`. The following MSTORE may
    clobber twelve bytes beyond the prefix, which the next root overwrites. -/
private def acc (H : Hashes Id) (sig : Bytes) (p a d : Wd) (i : ℕ) :=
  header p (addr₀ p d ||| (4 <<< 96)) ++ (List.range i).flatMap fun j => high (root H sig p a d j)

private theorem put_root (H : Hashes Id) (sig : Bytes) (p a d : Wd) (i : ℕ) (m : Mem)
    (seed : Seed m p) (h : m 96 (42+20*i) = acc H sig p a d i) :
    let u := store m (slot i) (root H sig p a d i)
    Seed u p ∧ u 96 (42+20*(i+1)) = acc H sig p a d (i+1) := by
  constructor
  · simpa only [Seed, store, slot, write, show 0+10 ≤ 138+20*i by omega,
      show 96+10 ≤ 138+20*i by omega, decide_true, Bool.true_or, ite_true] using seed
  · unfold slot store write
    rw [ite_eq_right (by simp; omega), max_eq_right (by omega), min_eq_left (by omega)]
    dsimp only
    rw [ite_eq_left (by omega), ite_eq_right (by omega), show 138+20*i-96 = 42+20*i by omega, h,
      show 96+(42+20*(i+1))-(138+20*i) = 20 by omega]
    simp [acc, List.range_succ, high]

private theorem trees (H : Hashes Id) (c : Input) (sig : Bytes) (hc : Data c sig)
    (p a d : Wd) (m : Mem) (seed : Seed m p) (hdr : m 96 42 = header p (addr₀ p d ||| (4 <<< 96)))
    (xs : List Wd) (room : xs.length ≤ 10) (i : ℕ) (hi : i ≤ 17) :
    ∃ u : Mem, Steps H c 0x137 (bases a ++ d :: xs) m (start i) (bases a ++ d :: xs) u
      (1277*i - 12) ∧ Seed u p ∧ u 96 (42+20*i) = acc H sig p a d i := by
  induction i with
  | zero => exact ⟨m, .refl, seed, by simpa [acc] using hdr⟩
  | succ i ih =>
    obtain ⟨u, prev, hs, mem⟩ := ih (by omega)
    obtain ⟨v, nine, keep⟩ := climb H c sig hc u p a d hs xs room i hi 9 (by decide)
    obtain ⟨w, last, keep'⟩ := end_tree H c sig hc v p a d keep.1 (d :: xs)
      (by rw [List.length_cons]; omega) i hi
    have buf := put_root H sig p a d i w keep'.1 ((keep'.2 _).trans ((keep.2 _).trans mem))
    have cost : 1277*(i+1) - 12 = (1277*i - 12) + (leafCost i + 118*9 + 120) := by
      unfold leafCost; split <;> omega
    rw [cost]
    exact ⟨_, prev.trans (nine.trans last), buf⟩

private theorem finish (H : Hashes Id) (c : Input) (m : Mem) (a d : Wd)
    (xs : List Wd) (room : xs.length ≤ 10) :
    Steps H c 0x1977 (bases a ++ d :: xs) m 0x1988 (hash H (m 96 382) :: xs) m 130 := by
  refine .line (body (ops := Listing.b1977.ops) (top := 478) (by rfl) ?_ (by block_rfl) (by decide))
  rw [List.length_append, List.length_cons]
  change 10 + (xs.length + 1) + 14 ≤ 1024
  omega

end Fors

open Fors in
theorem forest_run (H : Hashes Id) (c : Input) (sig : Bytes) (hc : Data c sig) (p d : Wd)
    (m : Mem) (seed : Seed m p) (hdr : m 96 42 = header p (addr₀ p d ||| (4 <<< 96)))
    (xs : List Wd) (room : xs.length ≤ 10) :
    ∃ u : Mem, Steps H c 0x137 (bases (addr₀ p d ||| (3 <<< 96)) ++ d :: xs) m
      0x1988 (forest H sig p d :: xs) u 21827 ∧ Seed u p := by
  let a := addr₀ p d ||| (3 <<< 96)
  obtain ⟨u, run, hs, mem⟩ := trees H c sig hc p a d m seed hdr xs room 17 (by decide)
  have last := Fors.finish H c u a d xs room
  change u 96 382 = acc H sig p a d 17 at mem
  rw [mem] at last
  exact ⟨u, run.trans last, hs⟩

end leanSphincs.Evm.Geas
