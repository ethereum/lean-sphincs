module

public import Proof.Geas.ForsStep
import Proof.Evm.Reduction

@[expose] public section
namespace leanSphincs.Evm.Geas.Fors
open Spec

private theorem first_index (d : Wd) : d >>> 246 = forsIndex d 0 := by
  change d >>> 246 = ((d >>> 246) &&& (1023 : Wd)) ||| 0#256
  rw [BitVec.or_zero]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (1023 : Wd).toNat = 2^10 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt]
  have := d.isLt
  omega

private def leafMem (m : Mem) (a t w : Wd) := store (store m 42 w) 10 (a ||| t)

def leafCost (i : ℕ) := if i = 0 then 83 else 95

private theorem leaf_exec (H : Hashes Id) (c : Input) (m : Mem) (a d : Wd) (xs : List Wd)
    (i : ℕ) (hi : i < 17) :
    let t := forsIndex d i
    let u := leafMem m a t (load c.data (324 + off i))
    (leafOps i).foldlM (straight H c) ⟨bases a ++ d :: xs,m,0,0⟩ =
      some ⟨hash H (u 0 62) :: t :: (bases a ++ d :: xs),u,leafCost i,74⟩ := by
  dsimp only
  by_cases h : i = 0
  · subst i
    rw [← first_index]
    block_rfl
  let t := BitVec.ofNat 256 (1024*i % 65536) |||
    (1023 &&& (d >>> (BitVec.ofNat 256 ((246-10*i) % 256)).toNat))
  let u := leafMem m a t (load c.data (BitVec.ofNat 256 ((324+off i) % 65536)).toNat)
  have e : (leafOps i).foldlM (straight H c) ⟨bases a ++ d :: xs,m,0,0⟩ =
      some ⟨hash H (u 0 62) :: t :: (bases a ++ d :: xs),u,95,74⟩ := by
    rw [leafOps, ite_eq_right h]
    block_rfl
  have ht : t = forsIndex d i := by
    unfold t forsIndex
    rw [Nat.mod_eq_of_lt (by omega : 1024*i < 65536), Nat.mod_eq_of_lt (by omega : 246-10*i < 256),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.and_comm, BitVec.or_comm]
  unfold u at e
  rwa [ht, push_nat _ (by unfold off; omega), ← show leafCost i = 95 from ite_eq_right h] at e

theorem begin_tree (H : Hashes Id) (c : Input) (sig : Bytes) (hc : Data c sig) (m : Mem)
    (p a d : Wd) (seed : Seed m p) (xs : List Wd) (room : xs.length ≤ 10)
    (i : ℕ) (hi : i < 17) :
    let t := forsIndex d i
    ∃ u : Mem, Steps H c (start i) (bases a ++ d :: xs) m
      (pc i 0) (leaf H sig p a t i :: t :: (bases a ++ d :: xs)) u (leafCost i) ∧ Keep m u p := by
  let t := forsIndex d i
  let u := leafMem m a t (load sig (off i))
  have h : ∀ n, u 96 n = m 96 n := by simp [u, leafMem, store, write]
  have read : u 0 62 = header p (t ||| a) ++ high (load sig (off i)) := by
    simp [u, leafMem, store, write, high, header, length_bytes, seed.1, BitVec.or_comm a t]
  unfold u t at read
  have e := leaf_exec H c m a d xs i hi
  dsimp only at e
  rw [hc.loadAt _ (by unfold off; omega), read] at e
  refine ⟨u, .line (body (leaf_fetch ⟨i,hi⟩) ?_ e (by decide)), ⟨⟨seed.1,(h _).trans seed.2⟩,h⟩⟩
  change (bases a ++ d :: xs).length + (leafOps i).length ≤ 1024
  simp only [leafOps, List.length_append, List.length_cons, List.length_nil, bases]
  split <;> simp only [List.length_cons, List.length_nil] <;> omega

/-- At the last level the remaining ten index bits have all been consumed.
    The PUSH5 constant combines the tree number with level ten. -/
private theorem top_index (d : Wd) (i : ℕ) (hi : i < 17) :
    forsIndex d i >>> 10 = BitVec.ofNat 256 i := by
  let k := ((d >>> (246-10*i)) &&& 1023).toNat
  have hk : k < 2^10 := by
    unfold k
    rw [BitVec.toNat_and]
    exact lt_of_le_of_lt Nat.and_le_right (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, forsIndex, BitVec.or_comm, BitVec.toNat_or,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1024*i < 2^256),
    Nat.mod_eq_of_lt (by omega : i < 2^256),
    show 1024*i = i <<< 10 by rw [Nat.shiftLeft_eq, Nat.mul_comm],
    ← Nat.shiftLeft_add_eq_or_of_lt hk, Nat.shiftLeft_eq]
  omega

private def constAddr (i : ℕ) (a : Wd) := BitVec.ofNat 256 ((42949672960+i) % 256^5) ||| a

private theorem root_addr (a d : Wd) (i : ℕ) (hi : i < 17) :
    constAddr i a = forsIndex d i >>> 10 ||| a ||| (BitVec.ofNat 256 10 <<< 32) := by
  have table : ∀ j : Fin 17, BitVec.ofNat 256 ((42949672960+j.val) % 256^5) =
      BitVec.ofNat 256 j.val ||| (BitVec.ofNat 256 10 <<< 32) := by decide +kernel
  rw [constAddr, top_index d i hi, table ⟨i,hi⟩, BitVec.or_assoc, BitVec.or_assoc,
    BitVec.or_comm _ a]

private def dst (i : ℕ) := (BitVec.ofNat 256 (slot i % (if i < 6 then 256 else 65536))).toNat

private theorem dst_eq (i : ℕ) (hi : i < 17) : dst i = slot i := by
  unfold dst slot
  rw [Nat.mod_eq_of_lt (by split <;> omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem root_exec (H : Hashes Id) (c : Input) (m : Mem) (x y a t : Wd)
    (xs : List Wd) (i : ℕ) (hi : i < 17) :
    let u := pair m x y (constAddr i a)
    (rootOps i).foldlM (straight H c) ⟨x :: y :: t :: (bases a ++ xs),m,0,0⟩ =
      some ⟨bases a ++ xs,store u (slot i) (hash H (u 0 82)),89,slot i + 32⟩ := by
  dsimp only
  rw [show slot i + 32 = max 94 (slot i + 32) from (max_eq_right (by unfold slot; omega)).symm,
    ← dst_eq i hi]
  unfold dst rootOps
  split <;> block_rfl

theorem end_tree (H : Hashes Id) (c : Input) (sig : Bytes) (hc : Data c sig) (m : Mem)
    (p a d : Wd) (seed : Seed m p) (xs : List Wd) (room : xs.length ≤ 14)
    (i : ℕ) (hi : i < 17) :
    let t := forsIndex d i
    ∃ u : Mem, Steps H c (pc i 9) (node H sig p a t i 9 :: (t >>> 9) :: (bases a ++ xs)) m
      (start (i+1)) (bases a ++ xs) (store u (slot i) (opening H sig p a t (off i))) 120 ∧
      Keep m u p := by
  have fetch : lookup (pc i 9 + 13) = some ⟨rootOps i,0,start (i+1)⟩ := root_fetch ⟨i,hi⟩
  have size : (bases a ++ xs).length ≤ 24 := by rw [List.length_append]; change 10 + _ ≤ _; omega
  let t := forsIndex d i
  let v := node H sig p a t i 9
  let w := load sig (sibling i 9)
  let x := left (t >>> 9) v w
  let y := right (t >>> 9) v w
  have h := order H c sig hc m v (t >>> 9) (bases a ++ xs) size i 9 hi (by decide)
    (by rw [target, fetch]; rfl)
  have e := root_exec H c m x y a (t >>> 9) xs i hi
  dsimp only at e
  have hh : hash H (pair m x y (constAddr i a) 0 82) = opening H sig p a t (off i) :=
    pair_hash H sig hc.len m p a t _ i 9 hi (by decide) seed (root_addr a d i hi)
  rw [hh] at e
  refine ⟨pair m x y (constAddr i a), h.trans (.line (body fetch ?_ e ?_)),
    pair_keep _ _ _ _ _ seed⟩
  · change (bases a ++ xs).length + 3 + 16 ≤ 1024; omega
  · unfold limit slot; omega

end leanSphincs.Evm.Geas.Fors
