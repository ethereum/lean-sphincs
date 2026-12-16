module

public import Proof.Geas.PathLevel

@[expose] public section
namespace leanSphincs.Evm.Geas
open Spec

namespace Hypertree

private def gas (i : ℕ) := 124 * min i 12 + 121 * (i - 12)

private theorem gas_succ (i : ℕ) :
    gas (i+1) = gas i + 31 + (if i+1 ≤ 12 then 93 else 90) := by
  unfold gas; split <;> omega

private theorem shift (t : Wd) (i : ℕ) : (t >>> i) >>> 1 = t >>> (i+1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_add]

private theorem byte_index {height : ℕ} {t : Wd} (ht : t.toNat < 2^height) (hh : height ≤ 20)
    {i : ℕ} (hi : 12 ≤ i+1) : ((t >>> i) >>> 1).toNat < 256 := by
  rw [shift, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.div_lt_iff_lt_mul (by positivity)]
  change t.toNat < 2^8 * 2^(i+1)
  rw [← pow_add]
  exact lt_of_lt_of_le ht (Nat.pow_le_pow_right (by decide) (by omega))

private theorem exhausted {height : ℕ} {t : Wd} (ht : t.toNat < 2^height) : t >>> height = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt ht]
  rfl

/-- Up to (but not including) the root, keep the remaining index and the address on the stack. -/
private theorem levels (H : Hashes Id) (c : Input) (sig : Bytes) (hc : Data c sig)
    (p a t v : Wd) (m : Mem) (seed : Seed m p) (xs : List Wd) (room : xs.length ≤ 10)
    (off height start stop : ℕ) (layout : Layout off height start stop)
    (fit : off + 20*height ≤ 6772) (hh : height ≤ 20) (ht : t.toNat < 2^height)
    (ha : a <<< 192 = 0) (i : ℕ) (hi : i < height) :
    ∃ u : Mem, Steps H c start (v :: t :: a :: xs) m (levelPc start i)
      (path H sig p a t off v i :: (t >>> i) :: a :: xs) u (gas i) ∧
      Seed u p ∧ (12 ≤ i → Frame u p a) := by
  induction i with
  | zero =>
    rw [show t >>> 0 = t by simp]
    exact ⟨m, .refl, seed, fun h => by omega⟩
  | succ i ih =>
    obtain ⟨u, prev, su, fu⟩ := ih (by omega)
    obtain ⟨br, sw, code, bound⟩ := layout ⟨i, by omega⟩
    rw [ite_eq_right (Nat.ne_of_lt hi)] at code
    have dst : target (levelPc start i + 13) = true := by
      rw [target, code]; split <;> rfl
    obtain ⟨l, r, order, pair⟩ := ordered H c sig hc (off + 20*i) (levelPc start i)
      (by omega) bound br sw dst u (path H sig p a t off v i) (t >>> i) a xs room
    obtain ⟨w, step, s, f⟩ := advance H c u p l r (t >>> i) a xs room (levelPc start i + 13)
      (levelPc start (i+1)) (i+1) (by omega) code su ha (fun h => fu (by omega)) (byte_index ht hh)
    rw [pair, shift] at step
    rw [gas_succ]
    exact ⟨w, (prev.trans order).trans step, s, f⟩

private theorem run (H : Hashes Id) (c : Input) (sig : Bytes) (hc : Data c sig)
    (p a t v : Wd) (m : Mem) (seed : Seed m p) (xs : List Wd) (room : xs.length ≤ 10)
    (off n start stop : ℕ) (layout : Layout off (n+1) start stop)
    (fit : off + 20*(n+1) ≤ 6772) (hh : n+1 ≤ 20) (ht : t.toNat < 2^(n+1))
    (ha : a <<< 192 = 0) :
    ∃ u : Mem, Steps H c start (v :: t :: a :: xs) m stop
      (path H sig p a t off v (n+1) :: xs) u (gas n + 31 + 80) ∧ Seed u p := by
  obtain ⟨u, prev, su, _⟩ := levels H c sig hc p a t v m seed xs room off (n+1) start stop
    layout fit hh ht ha n (by omega)
  obtain ⟨br, sw, code, bound⟩ := layout ⟨n, by omega⟩
  rw [ite_eq_left (show n+1 = n+1 from rfl)] at code
  have dst : target (levelPc start n + 13) = true := by rw [target, code]; rfl
  obtain ⟨l, r, order, pair⟩ := ordered H c sig hc (off + 20*n) (levelPc start n)
    (by omega) bound br sw dst u (path H sig p a t off v n) (t >>> n) a xs room
  have root := run_root H c u l r (t >>> n) a xs room (levelPc start n + 13) stop (n+1)
    (by omega) code
  dsimp only at root
  rw [full_read su, pair] at root
  rw [path, exhausted ht]
  exact ⟨_, (prev.trans order).trans root, full_seed su _ _ _ _ _⟩

end Hypertree

open Hypertree in
theorem path_run (H : Hashes Id) (c : Input) (sig : Bytes) (hc : Data c sig) (p a t v : Wd)
    (m : Mem) (seed : Seed m p) (xs : List Wd) (room : xs.length ≤ 10)
    (off height pc stop cost : ℕ)
    (row : (off,height,pc,stop,cost) = (4564,5,0x19a6,0x1a69,607) ∨
      (off,height,pc,stop,cost) = (5468,5,0x1ab5,0x1b78,607) ∨
      (off,height,pc,stop,cost) = (6372,20,0x1bb5,0x1eb4,2446))
    (ht : t.toNat < 2^height) (ha : a <<< 192 = 0) :
    ∃ u : Mem, Steps H c pc (v :: t :: a :: xs) m stop
      (path H sig p a t off v height :: xs) u cost ∧ Seed u p := by
  simp only [Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact Hypertree.run H c sig hc p a t v m seed xs room _ 4 _ _ layout₀ (by decide) (by decide) ht ha
  · exact Hypertree.run H c sig hc p a t v m seed xs room _ 4 _ _ layout₁ (by decide) (by decide) ht ha
  · exact Hypertree.run H c sig hc p a t v m seed xs room _ 19 _ _ layout₂ (by decide) (by decide) ht ha

end leanSphincs.Evm.Geas
