module

public import Proof.Evm.Start
public import Proof.Evm.PathRun
import Proof.Evm.Reduction
import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace leanSphincs.Evm
open Spec

namespace ForsRun

private def pc (i : ℕ) : ℕ :=
  [0x2ba4,0x2bbe,0x2bd9,0x2bf4,0x2c0f,0x2c2a,0x2c45,0x2c61,0x2c7d,
   0x2c99,0x2cb5,0x2cd1,0x2ced,0x2d09,0x2d25,0x2d41,0x2d54].getD i 0

private def block (i : ℕ) : Block :=
  [b2ba4,b2bbe,b2bd9,b2bf4,b2c0f,b2c2a,b2c45,b2c61,b2c7d,
   b2c99,b2cb5,b2cd1,b2ced,b2d09,b2d25].getD i b2d41

private theorem valid (i : ℕ) (hi : i ≤ 16) : Dest program (BitVec.ofNat 256 (pc i)).toNat := by
  interval_cases i
  · exact dest_2ba4
  · exact dest_2bbe
  · exact dest_2bd9
  · exact dest_2bf4
  · exact dest_2c0f
  · exact dest_2c2a
  · exact dest_2c45
  · exact dest_2c61
  · exact dest_2c7d
  · exact dest_2c99
  · exact dest_2cb5
  · exact dest_2cd1
  · exact dest_2ced
  · exact dest_2d09
  · exact dest_2d25
  · exact dest_2d41
  · exact dest_2d54

private def extra (c : Input) (p r n d : Wd) :=
  addr₀ p d :: 0x2d69 :: (2 <<< 96) :: base₀ p d :: lowStack c p r n d

private def scratch (c : Input) (p r n d : Wd) (i : ℕ) :=
  if i < 16 then saved c (addr₀ p d ||| (3 <<< 96)) d (forestStack c p r n d) else extra c p r n d

private def call (c : Input) (p r n d : Wd) (i : ℕ) :=
  forsIndex d i :: (addr₀ p d ||| (3 <<< 96)) :: ptr c (20+220*i) ::
    BitVec.ofNat 256 (pc i) :: scratch c p r n d i

private def deposit (μ : Mem) (v : Wd) (i : ℕ) := store μ (138+20*i) v

private theorem next (H : Hashes Id) (c : Input) (μ : Mem) (v p r n d : Wd) (i : ℕ) (hi : i < 16) :
    Body program H c 950 (BitVec.ofNat 256 (pc i)).toNat (v :: scratch c p r n d i) μ (block i)
      (0xa9 :: call c p r n d (i+1)) (deposit μ v i) (if i < 15 then 46 else 31) (170+20*i) := by
  unfold call
  rw [forsIndex, BitVec.or_comm ((d >>> _) &&& _)]
  interval_cases i <;>
    exact ⟨by block_rfl, by change 25 + (block _).ops.length ≤ 1024; decide, by block_rfl, by decide⟩

private theorem exit (i : ℕ) (hi : i < 16) : (block i).exit = 86 := by
  interval_cases i <;> block_rfl

private def root (H : Hashes Id) (sig : Bytes) (p d : Wd) (i : ℕ) :=
  opening H sig p (addr₀ p d ||| (3 <<< 96)) (forsIndex d i) (20+220*i)

private def acc (H : Hashes Id) (sig : Bytes) (p d : Wd) (i : ℕ) :=
  header p (addr₀ p d ||| (4 <<< 96)) ++ (List.range i).flatMap fun j => high (root H sig p d j)

private theorem preserve (μ : Mem) (p v : Wd) (i : ℕ) (hμ : Seed μ p) : Seed (deposit μ v i) p := by
  simpa only [Seed, deposit, store, write, show 0+10 ≤ 138+20*i by omega,
    show 96+10 ≤ 138+20*i by omega, decide_true, Bool.true_or, ite_true] using hμ

private theorem append (H : Hashes Id) (sig : Bytes) (μ : Mem) (p d : Wd) (i : ℕ)
    (h : μ 96 (42+20*i) = acc H sig p d i) :
    deposit μ (root H sig p d i) i 96 (42+20*(i+1)) = acc H sig p d (i+1) := by
  unfold deposit store write
  rw [ite_eq_right (by simp; omega), max_eq_right (by omega), min_eq_left (by omega)]
  dsimp only
  rw [ite_eq_left (by omega), ite_eq_right (by omega), show 138+20*i-96 = 42+20*i by omega, h,
      show 96+(42+20*(i+1))-(138+20*i) = 20 by omega]
  simp [acc, List.range_succ, high]

private theorem last (H : Hashes Id) (c : Input) (μ : Mem) (v p r n d : Wd) :
    Body program H c 950 0x2d54 (v :: extra c p r n d) μ b2d54
      (0x19f1 :: hash H (deposit μ v 16 96 382) :: ptr c 3760 :: extra c p r n d)
      (deposit μ v 16) 130 490 := by
  exact ⟨fetch_2d54, by change 19 + 11 ≤ 1024; decide, by block_rfl, by decide⟩

set_option maxRecDepth 4096 in
theorem forest_run (H : Hashes Id) (c : Input) (out sig : Bytes) (μ : Mem) (p r n d : Wd)
    (g : ℕ) (hc : Calldata c sig) (hμ : Seed μ p)
    (init : μ 96 42 = header p (addr₀ p d ||| (4 <<< 96)))
    (k : ∀ ν : Mem, Seed ν p → Run H c out 0x19f1
      (forest H sig p d :: ptr c 3760 :: addr₀ p d :: 0x2d69 :: (2 <<< 96) :: base₀ p d ::
        lowStack c p r n d) ν g) :
    Run H c out 0xa9 (forsIndex d 0 :: (addr₀ p d ||| (3 <<< 96)) :: ptr c 20 :: 0x2ba4 ::
      saved c (addr₀ p d ||| (3 <<< 96)) d (forestStack c p r n d)) μ (g+24158) := by
  suffices loop : ∀ fuel i : ℕ, i + fuel = 16 → ∀ m : Mem, Seed m p →
      m 96 (42+20*i) = acc H sig p d i →
      Run H c out 0xa9 (call c p r n d i) m (g + 138 + 1363*(fuel+1) + 54*fuel - 15*min fuel 1) by
    exact (loop 16 0 rfl μ hμ (by simpa [acc] using init)).more (by omega)
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
    intro i hi m hs hm
    have depth : (scratch c p r n d i).length ≤ 100 := by
      unfold scratch
      split <;> simp [extra, saved, forestStack, lowStack, midStack, topStack, finalStack]
    have eq : g + 138 + 1363*(fuel+1) + 54*fuel - 15*min fuel 1 =
        (g + 138 + 1363*fuel + 54*fuel - 15*min fuel 1) + 1363 := by omega
    rw [eq]
    refine opening_run H c out sig m p _ _ _ _ (20+220*i) _ hc hs.1 (by omega) depth (valid i (by omega)) ?_
    intro u hu hv
    have seed : Seed u p := ⟨hu.trans hs.1, (hv 10).trans hs.2⟩
    have mem := append H sig u p d i ((hv _).trans hm)
    have kept := preserve u p (root H sig p d i) i seed
    by_cases h : i < 16
    · have recCall := ih (fuel-1) (by omega) (i+1) (by omega) _ kept mem
      exact .jump (next H c u (root H sig p d i) p r n d i h) (exit i h) dest_a9
        (by split <;> omega) recCall
    · have endIndex : i = 16 := by omega
      subst i
      have lastBody := last H c u (root H sig p d 16) p r n d
      change deposit u (root H sig p d 16) 16 96 382 = acc H sig p d 17 at mem
      rw [mem] at lastBody
      exact .jump lastBody rfl dest_19f1 (by omega) (k _ kept)

end ForsRun
end leanSphincs.Evm
