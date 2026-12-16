module

public import Proof.Geas.ForsCode
import Proof.Evm.Reduction
import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace leanSphincs.Evm.Geas.Fors
open Spec

def left (t v w : Wd) := if t &&& 1 = 0 then v else w
def right (t v w : Wd) := if t &&& 1 = 0 then w else v

theorem push_nat (x : ℕ) (hx : x < 65536) : (BitVec.ofNat 256 (x % 65536)).toNat = x := by
  rw [Nat.mod_eq_of_lt hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem branch_body (H : Hashes Id) (c : Input) (m : Mem) (v t : Wd)
    (xs : List Wd) (room : xs.length ≤ 24) (q src : ℕ) (hs : src < 65536) (hq : q+13 < 65536)
    (fetch : lookup q = some ⟨branchOps src (q+13),87,q+12⟩) :
    Body H c q (v :: t :: xs) m (q+12) 87
      (BitVec.ofNat 256 (q+13) :: (t &&& 1) :: load c.data src :: v :: t :: xs) m 18 := by
  refine body (top := 0) fetch (by change xs.length + 2 + 6 ≤ 1024; omega) ?_ (by decide)
  have exec : (branchOps src (q+13)).foldlM (straight H c) ⟨v :: t :: xs, m, 0, 0⟩ =
      some ⟨BitVec.ofNat 256 ((q+13) % 65536) :: (t &&& 1) ::
        load c.data (BitVec.ofNat 256 (src % 65536)).toNat :: v :: t :: xs, m, 18, 0⟩ := by
    block_rfl
  rwa [push_nat src hs, Nat.mod_eq_of_lt hq] at exec

/-- A clear low bit takes the SWAP1 fallthrough. A set bit jumps straight to
    the stores, so we charge the three extra gas only in the worst case. -/
theorem order (H : Hashes Id) (c : Input) (sig : Bytes) (hc : Data c sig) (m : Mem) (v t : Wd)
    (xs : List Wd) (room : xs.length ≤ 24) (i z : ℕ) (hi : i < 17) (hz : z < 10)
    (dst : target (pc i z + 13) = true) :
    let w := load sig (sibling i z)
    Steps H c (pc i z) (v :: t :: xs) m (pc i z + 13)
      (left t v w :: right t v w :: t :: xs) m 31 := by
  have hp : pc i z + 13 < 65536 := by unfold pc start; split <;> omega
  have hw : sibling i z + 32 ≤ 6772 := by unfold sibling off; omega
  have b := branch_body H c m v t xs room (pc i z) (324 + sibling i z) (by omega) hp
    (branch_fetch ⟨i,hi⟩ ⟨z,hz⟩)
  rw [hc.loadAt _ hw] at b
  have hd : (BitVec.ofNat 256 (pc i z + 13)).toNat = pc i z + 13 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have jump := Steps.branch b (fun _ => hd.symm ▸ dst)
  rw [hd] at jump
  dsimp only [left, right]
  by_cases h : t &&& 1 = 0
  · rw [ite_eq_left h] at jump
    rw [ite_eq_left h, ite_eq_left h]
    refine jump.trans (.line (body (top := 0) (fee := 3) (swap_fetch ⟨i,hi⟩ ⟨z,hz⟩) ?_ ?_ (by decide)))
    · change xs.length + 3 + 1 ≤ 1024; omega
    · block_rfl
  · rw [ite_eq_right h] at jump
    rw [ite_eq_right h, ite_eq_right h]
    exact jump.more (by decide)

def leaf (H : Hashes Id) (sig : Bytes) (p a t : Wd) (i : ℕ) :=
  hash H (header p (t ||| a) ++ high (load sig (off i)))

def node (H : Hashes Id) (sig : Bytes) (p a t : Wd) (i z : ℕ) :=
  path H sig p a t (off i + 20) (leaf H sig p a t i) z

def pair (m : Mem) (x y ad : Wd) := store (store (store m 42 x) 62 y) 10 ad

def Keep (m u : Mem) (p : Wd) := Seed u p ∧ ∀ n, u 96 n = m 96 n

theorem pair_keep (m : Mem) (x y ad p : Wd) (seed : Seed m p) : Keep m (pair m x y ad) p := by
  have h : ∀ n, pair m x y ad 96 n = m 96 n := by simp [pair, store, write]
  exact ⟨⟨seed.1, (h _).trans seed.2⟩, h⟩

private theorem pair_read (m : Mem) (x y ad p : Wd) (seed : Seed m p) :
    pair m x y ad 0 82 = header p ad ++ (high x ++ high y) := by
  simp [pair, store, write, header, high, length_bytes, seed.1, List.append_assoc]

theorem pair_hash (H : Hashes Id) (sig : Bytes) (hlen : sig.length = 6772) (m : Mem)
    (p a t ad : Wd) (i z : ℕ) (hi : i < 17) (hz : z < 10) (seed : Seed m p)
    (addr : ad = t >>> (z+1) ||| a ||| (BitVec.ofNat 256 (z+1) <<< 32)) :
    let v := node H sig p a t i z
    let w := load sig (sibling i z)
    hash H (pair m (left (t >>> z) v w) (right (t >>> z) v w) ad 0 82) =
      node H sig p a t i (z+1) := by
  dsimp only
  rw [pair_read _ _ _ _ _ seed, addr]
  have hw : high (load sig (sibling i z)) = (sig.drop (sibling i z)).take 20 :=
    high_load _ _ (by unfold sibling off; omega)
  unfold node left right
  rw [path]
  split <;> rw [hw] <;> rfl

private theorem level_exec (H : Hashes Id) (c : Input) (m : Mem) (x y a t : Wd) (xs : List Wd)
    (z : ℕ) (hz : z < 9) :
    let u := pair m x y ((a ||| (BitVec.ofNat 256 (z+1) <<< 32)) ||| (t >>> 1))
    (levelOps z).foldlM (straight H c) ⟨x :: y :: t :: (bases a ++ xs),m,0,0⟩ =
      some ⟨hash H (u 0 82) :: (t >>> 1) :: (bases a ++ xs),u,87,94⟩ := by
  dsimp only
  interval_cases z <;> block_rfl

private theorem shift_step (t : Wd) (z : ℕ) : t >>> z >>> 1 = t >>> (z+1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, pow_succ _ z]

/-- The first nine levels duplicate their precomputed address from the stack. -/
theorem level (H : Hashes Id) (c : Input) (sig : Bytes) (hc : Data c sig) (m : Mem)
    (p a t : Wd) (seed : Seed m p) (xs : List Wd) (room : xs.length ≤ 14)
    (i z : ℕ) (hi : i < 17) (hz : z < 9) :
    ∃ u : Mem, Steps H c (pc i z) (node H sig p a t i z :: (t >>> z) :: (bases a ++ xs)) m
      (pc i (z+1)) (node H sig p a t i (z+1) :: (t >>> (z+1)) :: (bases a ++ xs)) u 118 ∧
      Keep m u p := by
  have fetch : lookup (pc i z + 13) = some ⟨levelOps z,0,pc i (z+1)⟩ :=
    level_fetch ⟨i,hi⟩ ⟨z,hz⟩
  have size : (bases a ++ xs).length ≤ 24 := by rw [List.length_append]; change 10 + _ ≤ _; omega
  let v := node H sig p a t i z
  let w := load sig (sibling i z)
  let x := left (t >>> z) v w
  let y := right (t >>> z) v w
  have h := order H c sig hc m v (t >>> z) (bases a ++ xs) size i z hi (by omega)
    (by rw [target, fetch]; rfl)
  have e := level_exec H c m x y a (t >>> z) xs z hz
  dsimp only at e
  rw [shift_step] at e
  let ad := (a ||| (BitVec.ofNat 256 (z+1) <<< 32)) ||| (t >>> (z+1))
  have hh : hash H (pair m x y ad 0 82) = node H sig p a t i (z+1) :=
    pair_hash H sig hc.len m p a t ad i z hi (by omega) seed
      (by unfold ad; rw [BitVec.or_comm _ (t >>> _), BitVec.or_assoc])
  rw [hh] at e
  refine ⟨pair m x y ad, h.trans (.line (body fetch ?_ e (by decide))), pair_keep _ _ _ _ _ seed⟩
  change (bases a ++ xs).length + 3 + 15 ≤ 1024
  omega

end leanSphincs.Evm.Geas.Fors
