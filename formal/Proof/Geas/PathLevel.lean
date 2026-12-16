module

public import Proof.Geas.PathCode
public import Proof.Geas.PathMemory
import Proof.Evm.Reduction

@[expose] public section
namespace leanSphincs.Evm.Geas.Hypertree
open Spec

private def push2 (i : ℕ) := BitVec.ofNat 256 (i % 256^2)

private theorem push2_nat (i : ℕ) (hi : i < 65536) : (push2 i).toNat = i := by
  rw [push2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 256^2 from hi),
    Nat.mod_eq_of_lt (by omega)]

/-- The conditional SWAP1 orders the child and the sibling by the low index bit. -/
theorem ordered (H : Hashes Id) (c : Input) (sig : Bytes) (hc : Data c sig)
    (pos pc : ℕ) (fit : pos + 20 ≤ 6772) (bound : pc+13 < 65536)
    (br : lookup pc = some ⟨branchOps pos pc, 87, pc+12⟩)
    (sw : lookup (pc+12) = some ⟨[⟨144,0⟩], 0, pc+13⟩)
    (dst : target (pc+13) = true) (m : Mem) (v t a : Wd) (xs : List Wd) (room : xs.length ≤ 10) :
    ∃ l r : Wd, Steps H c pc (v :: t :: a :: xs) m (pc+13) (l :: r :: t :: a :: xs) m 31 ∧
      high l ++ high r = if t &&& 1 = 0 then high v ++ (sig.drop pos).take 20
                         else (sig.drop pos).take 20 ++ high v := by
  have b : Body H c pc (v :: t :: a :: xs) m (pc+12) 87
      (push2 (pc+13) :: (t &&& 1) :: load c.data (push2 (324+pos)).toNat :: v :: t :: a :: xs) m 18 := by
    refine body (top := 0) br ?_ (by block_rfl) (by decide)
    change xs.length + 3 + 6 ≤ 1024; omega
  rw [push2_nat _ (by omega)] at b
  have s := Steps.branch b (fun _ => by rw [push2_nat _ bound]; exact dst)
  rw [push2_nat _ bound] at s
  let w := load c.data (324+pos)
  have hw : high w = (sig.drop pos).take 20 := hc.highAt _ fit
  by_cases bit : t &&& 1 = 0
  · rw [ite_eq_left bit] at s
    refine ⟨v, w, s.trans (g := 3) (.line ?_), by rw [ite_eq_left bit, hw]⟩
    refine body (top := 0) sw ?_ (by block_rfl) (by decide)
    change xs.length + 4 + 1 ≤ 1024; omega
  · rw [ite_eq_right bit] at s
    exact ⟨w, v, s.more (by decide), by rw [ite_eq_right bit, hw]⟩

private def push5 (j : ℕ) := BitVec.ofNat 256 (j * 2^32 % 256^5)

private theorem push5_eq (j : ℕ) (hj : j < 256) : push5 j = BitVec.ofNat 256 j <<< 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [push5, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : j < 2^256), Nat.mod_eq_of_lt (by omega : j * 2^32 < 256^5)]

private theorem run_full (H : Hashes Id) (c : Input) (m : Mem) (l r t a : Wd)
    (xs : List Wd) (room : xs.length ≤ 10) (pc next j : ℕ) (hj : j < 256)
    (code : lookup pc = some ⟨fullOps j, 0, next⟩) :
    let u := full m l r a (t >>> 1) j
    Steps H c pc (l :: r :: t :: a :: xs) m next (hash H (u 0 82) :: (t >>> 1) :: a :: xs) u 93 := by
  have b : let u := store (Pair m l r) 10 ((t >>> 1) ||| (push5 j ||| a))
           Body H c pc (l :: r :: t :: a :: xs) m next 0 (hash H (u 0 82) :: (t >>> 1) :: a :: xs) u 93 := by
    refine body (top := 94) code ?_ (by block_rfl) (by decide)
    change xs.length + 4 + 17 ≤ 1024; omega
  dsimp only at b
  rw [BitVec.or_comm (push5 j), ← BitVec.or_assoc, push5_eq j hj] at b
  exact .line b

private theorem run_patch (H : Hashes Id) (c : Input) (m : Mem) (l r t a : Wd)
    (xs : List Wd) (room : xs.length ≤ 10) (pc next j : ℕ) (hj : j < 256)
    (code : lookup pc = some ⟨byteOps j, 0, next⟩) :
    let u := patch m l r (t >>> 1) j
    Steps H c pc (l :: r :: t :: a :: xs) m next (hash H (u 0 82) :: (t >>> 1) :: a :: xs) u 90 := by
  have b : let u := patch m l r (t >>> 1) (j % 256)
           Body H c pc (l :: r :: t :: a :: xs) m next 0 (hash H (u 0 82) :: (t >>> 1) :: a :: xs) u 90 := by
    refine body (top := 94) code ?_ (by block_rfl) (by decide)
    change xs.length + 4 + 16 ≤ 1024; omega
  rw [Nat.mod_eq_of_lt hj] at b
  exact .line b

theorem run_root (H : Hashes Id) (c : Input) (m : Mem) (l r t a : Wd)
    (xs : List Wd) (room : xs.length ≤ 10) (pc next j : ℕ) (hj : j < 256)
    (code : lookup pc = some ⟨rootOps j, 0, next⟩) :
    let u := full m l r a 0 j
    Steps H c pc (l :: r :: t :: a :: xs) m next (hash H (u 0 82) :: xs) u 80 := by
  have b : let u := store (Pair m l r) 10 (push5 j ||| a)
           Body H c pc (l :: r :: t :: a :: xs) m next 0 (hash H (u 0 82) :: xs) u 80 := by
    refine body (top := 94) code ?_ (by block_rfl) (by decide)
    change xs.length + 4 + 13 ≤ 1024; omega
  dsimp only at b ⊢
  rw [BitVec.or_comm (push5 j), push5_eq j hj] at b
  unfold full address
  rw [show (0 : Wd) ||| a = a from BitVec.zero_or]
  exact .line b

/-- The twelfth full-word write establishes the frame for all subsequent byte writes. -/
theorem advance (H : Hashes Id) (c : Input) (m : Mem) (p l r t a : Wd)
    (xs : List Wd) (room : xs.length ≤ 10) (pc next j : ℕ) (hj : j < 256)
    (code : lookup pc = some ⟨if j ≤ 12 then fullOps j else byteOps j, 0, next⟩)
    (seed : Seed m p) (ha : a <<< 192 = 0) (fr : 12 < j → Frame m p a)
    (idx : 12 ≤ j → (t >>> 1).toNat < 256) :
    ∃ u : Mem, Steps H c pc (l :: r :: t :: a :: xs) m next
      (hash H (header p (address a (t >>> 1) j) ++ (high l ++ high r)) :: (t >>> 1) :: a :: xs) u
      (if j ≤ 12 then 93 else 90) ∧
      Seed u p ∧ (12 ≤ j → Frame u p a) := by
  by_cases h : j ≤ 12
  · rw [ite_eq_left h] at code ⊢
    refine ⟨full m l r a (t >>> 1) j, ?_, full_seed seed _ _ _ _ _,
      fun le => full_frame seed _ _ _ _ _ ha (idx le) hj⟩
    rw [← full_read seed]
    exact run_full H c m l r t a xs room pc next j hj code
  · rw [ite_eq_right h] at code ⊢
    have f := fr (by omega)
    refine ⟨patch m l r (t >>> 1) j, ?_, patch_seed seed _ _ _ _, fun _ => patch_frame f _ _ _ _⟩
    rw [← patch_read f l r _ j ha (idx (by omega)) hj]
    exact run_patch H c m l r t a xs room pc next j hj code

end leanSphincs.Evm.Geas.Hypertree
