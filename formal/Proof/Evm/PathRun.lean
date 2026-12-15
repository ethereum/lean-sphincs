module

public import Proof.Evm.Frame
public import Proof.Evm.Bytes
import Proof.Evm.Reduction

@[expose] public section

/-! The Merkle paths of the deployed runtime: the FORS opening `ba9` and the hypertree paths
`b238a` (height 5) and `b24e8` (height 18). Each block is a prologue, a run of identical rounds
and a tail; the rounds keep the node and its sibling at bytes 42..82 of memory. -/

namespace leanSphincs.Evm
open Spec

namespace PathRun

/-- The byte table of the node positions: byte 0 is 42, byte 1 is 62. -/
def K : Wd := 0x2a3e000000000000000000000000000000000000000000000000000000000000

def push (s : ℕ) : Op := if s < 256 then ⟨96, s⟩ else ⟨97, s⟩

/-- A round: hash the pair at 42 under level `j`, place the node by bit `j` and copy the sibling
from the offset pushed by `w`. `o` pushes the level. -/
def rnd (o : Op) (j : ℕ) (w : Op) : List Op :=
  [⟨129,0⟩, ⟨127,0x2a3e000000000000000000000000000000000000000000000000000000000000⟩, ⟨96,1⟩,
   ⟨133,0⟩, o, ⟨28,0⟩, ⟨100, j * 2^32⟩, ⟨129,0⟩, ⟨137,0⟩, ⟨23,0⟩, ⟨23,0⟩, ⟨96,10⟩, ⟨82,0⟩,
   ⟨22,0⟩, ⟨26,0⟩, ⟨96,82⟩, ⟨95,0⟩, ⟨32,0⟩, ⟨129,0⟩, ⟨82,0⟩, w, ⟨131,0⟩, ⟨1,0⟩, ⟨144,0⟩,
   ⟨96,104⟩, ⟨3,0⟩, ⟨55,0⟩]

/-- The last round `j` and the root hash of level `N`. -/
def tl (j N : ℕ) (w : Op) : List Op :=
  [w, ⟨127,0x2a3e000000000000000000000000000000000000000000000000000000000000⟩, ⟨96,1⟩,
   ⟨133,0⟩, ⟨96,j⟩, ⟨28,0⟩, ⟨100,j * 2^32⟩, ⟨129,0⟩, ⟨137,0⟩, ⟨23,0⟩, ⟨23,0⟩, ⟨96,10⟩,
   ⟨82,0⟩, ⟨22,0⟩, ⟨26,0⟩, ⟨145,0⟩, ⟨96,82⟩, ⟨95,0⟩, ⟨32,0⟩, ⟨131,0⟩, ⟨82,0⟩, ⟨1,0⟩,
   ⟨144,0⟩, ⟨96,104⟩, ⟨3,0⟩, ⟨55,0⟩, ⟨96,N⟩, ⟨28,0⟩, ⟨23,0⟩, ⟨23,0⟩, ⟨96,10⟩, ⟨82,0⟩,
   ⟨96,82⟩, ⟨95,0⟩, ⟨32,0⟩, ⟨144,0⟩]

/-- Rounds `j, …, j+n-1`; round `i` copies the sibling at offset `q + 20*i`. -/
def rounds (j n q : ℕ) : List Op :=
  (List.range' j n).flatMap fun i => rnd ⟨96,i⟩ i (push (q + 20*i))

/-- Prologue of the opening: the leaf hash. -/
def preO : List Op :=
  [⟨91,0⟩, ⟨96,20⟩, ⟨100,0xa00000000⟩, ⟨147,0⟩, ⟨128,0⟩, ⟨53,0⟩, ⟨96,42⟩, ⟨82,0⟩, ⟨130,0⟩,
   ⟨132,0⟩, ⟨23,0⟩, ⟨96,10⟩, ⟨82,0⟩, ⟨129,0⟩,
   ⟨127,0x2a3e000000000000000000000000000000000000000000000000000000000000⟩, ⟨96,1⟩, ⟨133,0⟩,
   ⟨22,0⟩, ⟨26,0⟩, ⟨96,62⟩, ⟨95,0⟩, ⟨32,0⟩, ⟨129,0⟩, ⟨82,0⟩, ⟨129,0⟩, ⟨131,0⟩, ⟨1,0⟩,
   ⟨144,0⟩, ⟨96,104⟩, ⟨3,0⟩, ⟨55,0⟩]

/-- Prologue of a path: place the value and the first sibling. -/
def preP (A : ℕ) : List Op :=
  [⟨91,0⟩, ⟨130,0⟩, ⟨96,20⟩, ⟨100,A⟩, ⟨149,0⟩, ⟨148,0⟩, ⟨129,0⟩, ⟨147,0⟩,
   ⟨127,0x2a3e000000000000000000000000000000000000000000000000000000000000⟩, ⟨96,1⟩, ⟨135,0⟩,
   ⟨22,0⟩, ⟨26,0⟩, ⟨144,0⟩, ⟨129,0⟩, ⟨82,0⟩, ⟨96,104⟩, ⟨3,0⟩, ⟨55,0⟩]

def X (t : Wd) (k : ℕ) : Wd := byte ((t >>> k) &&& 1) K

/-- Store the node at `x` and copy the sibling to the other half of 42..82. -/
def place (m : Mem) (x N : Wd) (S : Bytes) : Mem := write (store m x.toNat N) (104 - x).toNat 20 S

def ptop (top : ℕ) (x : Wd) : ℕ := max (max top (x.toNat + 32)) ((104 - x).toNat + 20)

def addr (t a : Wd) (k : ℕ) (hi : Wd) : Wd := (a ||| t >>> k) ||| hi

def rmem (H : Hashes Id) (c : Input) (m : Mem) (P t a : Wd) (k : ℕ) (hi so : Wd) : Mem :=
  place (store m 10 (addr t a k hi)) (X t k) (hash H (store m 10 (addr t a k hi) 0 82))
    (slice c.data (P + so).toNat 20)

def rtop (top : ℕ) (x : Wd) : ℕ := ptop (max (max top 42) 82) x

/-! ### Execution -/

theorem rnd_a (H : Hashes Id) (c : Input) (j s : ℕ) (P t a A : Wd) (rest : List Wd) (m : Mem)
    (cost top : ℕ) :
    (rnd ⟨96,j⟩ j ⟨96,s⟩).foldlM (step H c) ⟨P :: 20 :: t :: a :: A :: rest, m, cost, top⟩ =
      some ⟨P :: 20 :: t :: a :: A :: rest,
        rmem H c m P t a (BitVec.ofNat 256 (j % 256)).toNat (BitVec.ofNat 256 (j * 2^32 % 256^5))
          (BitVec.ofNat 256 (s % 256)), cost + 128,
        rtop top (X t (BitVec.ofNat 256 (j % 256)).toNat)⟩ := by
  block_rfl

theorem rnd_b (H : Hashes Id) (c : Input) (j s : ℕ) (P t a A : Wd) (rest : List Wd) (m : Mem)
    (cost top : ℕ) :
    (rnd ⟨96,j⟩ j ⟨97,s⟩).foldlM (step H c) ⟨P :: 20 :: t :: a :: A :: rest, m, cost, top⟩ =
      some ⟨P :: 20 :: t :: a :: A :: rest,
        rmem H c m P t a (BitVec.ofNat 256 (j % 256)).toNat (BitVec.ofNat 256 (j * 2^32 % 256^5))
          (BitVec.ofNat 256 (s % 65536)), cost + 128,
        rtop top (X t (BitVec.ofNat 256 (j % 256)).toNat)⟩ := by
  block_rfl

/-- First round of the opening: the level is duplicated, the sibling is at 40. -/
theorem rnd_o (H : Hashes Id) (c : Input) (P t a A : Wd) (rest : List Wd) (m : Mem)
    (cost top : ℕ) :
    (rnd ⟨129,0⟩ 1 ⟨96,40⟩).foldlM (step H c) ⟨P :: 20 :: t :: a :: A :: rest, m, cost, top⟩ =
      some ⟨P :: 20 :: t :: a :: A :: rest, rmem H c m P t a 1 0x100000000 40, cost + 128,
        rtop top (X t 1)⟩ := by
  block_rfl

/-- First round of a path: the level and the sibling offset are duplicated. -/
theorem rnd_p (H : Hashes Id) (c : Input) (P t a A : Wd) (rest : List Wd) (m : Mem)
    (cost top : ℕ) :
    (rnd ⟨129,0⟩ 1 ⟨129,0⟩).foldlM (step H c) ⟨P :: 20 :: t :: a :: A :: rest, m, cost, top⟩ =
      some ⟨P :: 20 :: t :: a :: A :: rest, rmem H c m P t a 1 0x100000000 20, cost + 128,
        rtop top (X t 1)⟩ := by
  block_rfl

theorem tl_a (H : Hashes Id) (c : Input) (j N s : ℕ) (P t a A ret : Wd) (xs : List Wd) (m : Mem)
    (cost top : ℕ) :
    (tl j N ⟨96,s⟩).foldlM (step H c) ⟨P :: 20 :: t :: a :: A :: ret :: xs, m, cost, top⟩ =
      some ⟨ret :: hash H (store (rmem H c m P t a (BitVec.ofNat 256 (j % 256)).toNat
          (BitVec.ofNat 256 (j * 2^32 % 256^5)) (BitVec.ofNat 256 (s % 256))) 10
          ((t >>> (BitVec.ofNat 256 (N % 256)).toNat ||| a) ||| A) 0 82) :: xs,
        store (rmem H c m P t a (BitVec.ofNat 256 (j % 256)).toNat
          (BitVec.ofNat 256 (j * 2^32 % 256^5)) (BitVec.ofNat 256 (s % 256))) 10
          ((t >>> (BitVec.ofNat 256 (N % 256)).toNat ||| a) ||| A), cost + 199,
        max (max (rtop top (X t (BitVec.ofNat 256 (j % 256)).toNat)) 42) 82⟩ := by
  block_rfl

theorem tl_b (H : Hashes Id) (c : Input) (j N s : ℕ) (P t a A ret : Wd) (xs : List Wd) (m : Mem)
    (cost top : ℕ) :
    (tl j N ⟨97,s⟩).foldlM (step H c) ⟨P :: 20 :: t :: a :: A :: ret :: xs, m, cost, top⟩ =
      some ⟨ret :: hash H (store (rmem H c m P t a (BitVec.ofNat 256 (j % 256)).toNat
          (BitVec.ofNat 256 (j * 2^32 % 256^5)) (BitVec.ofNat 256 (s % 65536))) 10
          ((t >>> (BitVec.ofNat 256 (N % 256)).toNat ||| a) ||| A) 0 82) :: xs,
        store (rmem H c m P t a (BitVec.ofNat 256 (j % 256)).toNat
          (BitVec.ofNat 256 (j * 2^32 % 256^5)) (BitVec.ofNat 256 (s % 65536))) 10
          ((t >>> (BitVec.ofNat 256 (N % 256)).toNat ||| a) ||| A), cost + 199,
        max (max (rtop top (X t (BitVec.ofNat 256 (j % 256)).toNat)) 42) 82⟩ := by
  block_rfl

theorem preO_exec (H : Hashes Id) (c : Input) (t a P ret : Wd) (xs : List Wd) (μ : Mem) :
    preO.foldlM (step H c) ⟨t :: a :: P :: ret :: xs, μ, 0, 0⟩ =
      some ⟨P :: 20 :: t :: a :: 0xa00000000 :: ret :: xs,
        place (store (store μ 42 (load c.data P.toNat)) 10 (a ||| t)) (byte (t &&& 1) K)
          (hash H (store (store μ 42 (load c.data P.toNat)) 10 (a ||| t) 0 62))
          (slice c.data (P + 20).toNat 20), 132,
        ptop (max (max (max 0 74) 42) 62) (byte (t &&& 1) K)⟩ := by
  block_rfl

theorem preP_exec (H : Hashes Id) (c : Input) (A : ℕ) (v t P a ret : Wd) (xs : List Wd)
    (μ : Mem) :
    (preP A).foldlM (step H c) ⟨v :: t :: P :: a :: ret :: xs, μ, 0, 0⟩ =
      some ⟨P :: 20 :: t :: a :: BitVec.ofNat 256 (A % 256^5) :: ret :: xs,
        place μ (byte (t &&& 1) K) v (slice c.data P.toNat 20), 58,
        ptop 0 (byte (t &&& 1) K)⟩ := by
  block_rfl

theorem ops_a9 : ba9.ops = preO ++ (rnd ⟨129,0⟩ 1 ⟨96,40⟩ ++
    (rounds 2 7 20 ++ tl (7+2) (7+3) (push (20 + 20*(7+2))))) := by
  block_rfl

theorem ops_238a : b238a.ops = preP 0x500000000 ++ (rnd ⟨129,0⟩ 1 ⟨129,0⟩ ++
    (rounds 2 2 0 ++ tl (2+2) (2+3) (push (0 + 20*(2+2))))) := by
  block_rfl

theorem ops_24e8 : b24e8.ops = preP 0x1200000000 ++ (rnd ⟨129,0⟩ 1 ⟨129,0⟩ ++
    (rounds 2 15 0 ++ tl (15+2) (15+3) (push (0 + 20*(15+2))))) := by
  block_rfl

theorem len_a9 : ba9.ops.length = 283 := by block_rfl
theorem len_238a : b238a.ops.length = 136 := by block_rfl
theorem len_24e8 : b24e8.ops.length = 487 := by block_rfl

theorem fold_app {H : Hashes Id} {c : Input} {l l' : List Op} {s s' : State}
    (h : l.foldlM (step H c) s = some s') :
    (l ++ l').foldlM (step H c) s = l'.foldlM (step H c) s' := by
  rw [List.foldlM_append, h]
  rfl

/-! ### Memory -/

theorem wout (m : Mem) (a size : ℕ) (data : Bytes) (i n : ℕ) (h : i + n ≤ a ∨ a + size ≤ i) :
    write m a size data i n = m i n := by
  rw [write, ite_eq_left (by simpa using h)]

theorem read10 (m : Mem) (w : Wd) : store m 10 w 0 82 = m 0 10 ++ bytes w ++ m 42 40 := by
  simp [store, write, length_bytes]

theorem and_one (w : Wd) : w &&& 1 = 0 ∨ w &&& 1 = 1 := by
  have h : (w &&& 1).toNat < 2 := by
    rw [BitVec.toNat_and]
    exact lt_of_le_of_lt Nat.and_le_right (by decide)
  rcases (by omega : (w &&& 1).toNat = 0 ∨ (w &&& 1).toNat = 1) with h | h
  · exact .inl (BitVec.eq_of_toNat_eq (by simpa using h))
  · exact .inr (BitVec.eq_of_toNat_eq (by simpa using h))

theorem X_eq (t : Wd) (k : ℕ) : X t k = if (t >>> k) &&& 1 = 0 then 42 else 62 := by
  unfold X
  rcases and_one (t >>> k) with h | h <;> rw [h] <;> decide

theorem ptop_le (top : ℕ) (t : Wd) (k : ℕ) (h : top ≤ 94) : ptop top (X t k) ≤ 94 := by
  rw [X_eq]
  split
  · have e : ((42 : Wd)).toNat = 42 ∧ ((104 : Wd) - 42).toNat = 62 := by decide
    simp only [ptop, e.1, e.2]
    omega
  · have e : ((62 : Wd)).toNat = 62 ∧ ((104 : Wd) - 62).toNat = 42 := by decide
    simp only [ptop, e.1, e.2]
    omega

theorem rtop_le (top : ℕ) (t : Wd) (k : ℕ) (h : top ≤ 94) : rtop top (X t k) ≤ 94 :=
  ptop_le _ t k (by omega)

/-- Memory holds the node of level `z` and its sibling at 42..82, ordered by bit `z`. -/
def Inv (μ m : Mem) (t : Wd) (z : ℕ) (node : Wd) (sib : Bytes) : Prop :=
  m 0 10 = μ 0 10 ∧ (∀ n, m 96 n = μ 96 n) ∧
    m 42 40 = if (t >>> z) &&& 1 = 0 then high node ++ sib else sib ++ high node

def sib (sig : Bytes) (o z : ℕ) : Bytes := (sig.drop (o + 20*z)).take 20

theorem place_inv (μ m : Mem) (t N : Wd) (z : ℕ) (S : Bytes) (hS : S.length = 20)
    (h0 : m 0 10 = μ 0 10) (h96 : ∀ n, m 96 n = μ 96 n) :
    Inv μ (place m (X t z) N S) t z N S := by
  unfold Inv
  rw [X_eq]
  by_cases hb : (t >>> z) &&& 1 = 0
  · have e : ((42 : Wd)).toNat = 42 ∧ ((104 : Wd) - 42).toNat = 62 := by decide
    simp only [hb, ite_true, place, e.1, e.2]
    refine ⟨?_, fun n => ?_, ?_⟩
    · rw [wout _ _ _ _ _ _ (by omega), store, wout _ _ _ _ _ _ (by omega), h0]
    · rw [wout _ _ _ _ _ _ (by omega), store, wout _ _ _ _ _ _ (by omega), h96]
    · simp [write, store, high, hS]
  · have e : ((62 : Wd)).toNat = 62 ∧ ((104 : Wd) - 62).toNat = 42 := by decide
    simp only [hb, ite_false, place, e.1, e.2]
    refine ⟨?_, fun n => ?_, ?_⟩
    · rw [wout _ _ _ _ _ _ (by omega), store, wout _ _ _ _ _ _ (by omega), h0]
    · rw [wout _ _ _ _ _ _ (by omega), store, wout _ _ _ _ _ _ (by omega), h96]
    · simp [write, store, high, hS]

theorem ptr_add (c : Input) (off s : ℕ) (h : off + s ≤ 6732) :
    (ptr c off + BitVec.ofNat 256 s).toNat = sigBase c + off + s := by
  have := sigBase_lt c
  rw [BitVec.toNat_add, ptr_nat c off (by omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : s < 2^256), Nat.mod_eq_of_lt (by omega)]

theorem sib_eq (c : Input) (sig : Bytes) (hc : Calldata c sig) (o z : ℕ) (h : o + 20*z + 20 ≤ 6732) :
    slice c.data (sigBase c + o + 20*z) 20 = sib sig o z := by
  rw [Nat.add_assoc, hc.copyAt _ _ h]
  rfl

theorem sib_length (sig : Bytes) (hs : sig.length = 6732) (o z : ℕ) (h : o + 20*z + 20 ≤ 6732) :
    (sib sig o z).length = 20 := by
  simp only [sib, List.length_take, List.length_drop, hs]
  omega

theorem path_succ (H : Hashes Id) (sig : Bytes) (p a t v : Wd) (o z : ℕ) :
    path H sig p a t o v (z+1) = hash H (header p ((t >>> (z+1)) ||| a |||
      (BitVec.ofNat 256 (z+1) <<< 32)) ++ if (t >>> z) &&& 1 = 0 then
        high (path H sig p a t o v z) ++ sib sig o z else sib sig o z ++ high (path H sig p a t o v z)) := by
  rfl

/-- The hash of the pair under the header of level `z+1`. -/
theorem hash_inv (H : Hashes Id) (sig : Bytes) (μ m : Mem) (p a t v hi : Wd) (o z : ℕ)
    (hμ : μ 0 10 = (bytes p).take 10) (hhi : hi = BitVec.ofNat 256 (z+1) <<< 32)
    (hI : Inv μ m t z (path H sig p a t o v z) (sib sig o z)) :
    hash H (store m 10 (addr t a (z+1) hi) 0 82) = path H sig p a t o v (z+1) := by
  rw [path_succ, read10, hI.1, hμ, hI.2.2, addr, hhi, BitVec.or_comm a]
  rfl

theorem rmem_inv (H : Hashes Id) (c : Input) (sig : Bytes) (μ : Mem) (p a t v : Wd) (o z : ℕ)
    (m : Mem) (P hi so : Wd) (hc : Calldata c sig) (hμ : μ 0 10 = (bytes p).take 10)
    (hhi : hi = BitVec.ofNat 256 (z+1) <<< 32) (hso : (P + so).toNat = sigBase c + o + 20*(z+1))
    (ho : o + 20*(z+1) + 20 ≤ 6732)
    (hI : Inv μ m t z (path H sig p a t o v z) (sib sig o z)) :
    Inv μ (rmem H c m P t a (z+1) hi so) t (z+1) (path H sig p a t o v (z+1))
      (sib sig o (z+1)) := by
  have hN := hash_inv H sig μ m p a t v hi o z hμ hhi hI
  obtain ⟨h0, h96, -⟩ := hI
  unfold rmem
  rw [hN, hso, sib_eq c sig hc o (z+1) ho]
  refine place_inv _ _ _ _ _ _ (sib_length sig hc.len o (z+1) ho) ?_ ?_
  · rw [store, wout _ _ _ _ _ _ (by omega), h0]
  · intro n
    rw [store, wout _ _ _ _ _ _ (by omega), h96]

theorem toNat_lvl (j : ℕ) (hj : j < 256) : (BitVec.ofNat 256 (j % 256)).toNat = j := by
  rw [Nat.mod_eq_of_lt hj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem hi_eq (j : ℕ) (hj : j < 256) :
    BitVec.ofNat 256 (j * 2^32 % 256^5) = BitVec.ofNat 256 j <<< 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : j < 2^256), Nat.mod_eq_of_lt (by omega : j * 2^32 < 256^5)]

theorem rndP (H : Hashes Id) (c : Input) (j s : ℕ) (P t a A : Wd) (rest : List Wd) (m : Mem)
    (cost top : ℕ) (hj : j < 256) (hs : s < 65536) :
    (rnd ⟨96,j⟩ j (push s)).foldlM (step H c) ⟨P :: 20 :: t :: a :: A :: rest, m, cost, top⟩ =
      some ⟨P :: 20 :: t :: a :: A :: rest,
        rmem H c m P t a j (BitVec.ofNat 256 j <<< 32) (BitVec.ofNat 256 s), cost + 128,
        rtop top (X t j)⟩ := by
  unfold push
  split
  · rw [rnd_a, toNat_lvl j hj, hi_eq j hj, Nat.mod_eq_of_lt ‹s < 256›]
  · rw [rnd_b, toNat_lvl j hj, hi_eq j hj, Nat.mod_eq_of_lt hs]

theorem tlP (H : Hashes Id) (c : Input) (j N s : ℕ) (P t a A ret : Wd) (xs : List Wd) (m : Mem)
    (cost top : ℕ) (hj : j < 256) (hN : N < 256) (hs : s < 65536) :
    (tl j N (push s)).foldlM (step H c) ⟨P :: 20 :: t :: a :: A :: ret :: xs, m, cost, top⟩ =
      some ⟨ret :: hash H (store (rmem H c m P t a j (BitVec.ofNat 256 j <<< 32)
          (BitVec.ofNat 256 s)) 10 ((t >>> N ||| a) ||| A) 0 82) :: xs,
        store (rmem H c m P t a j (BitVec.ofNat 256 j <<< 32) (BitVec.ofNat 256 s)) 10
          ((t >>> N ||| a) ||| A), cost + 199, max (max (rtop top (X t j)) 42) 82⟩ := by
  unfold push
  split
  · rw [tl_a, toNat_lvl j hj, toNat_lvl N hN, hi_eq j hj, Nat.mod_eq_of_lt ‹s < 256›]
  · rw [tl_b, toNat_lvl j hj, toNat_lvl N hN, hi_eq j hj, Nat.mod_eq_of_lt hs]

/-! ### Rounds -/

theorem rounds_run (H : Hashes Id) (c : Input) (sig : Bytes) (μ : Mem) (p a t v A : Wd)
    (rest : List Wd) (off q : ℕ) (hc : Calldata c sig) (hμ : μ 0 10 = (bytes p).take 10) :
    ∀ (n z : ℕ) (m : Mem) (cost top : ℕ), z + n < 256 → off + q + 20*(z+n) + 20 ≤ 6732 →
      Inv μ m t z (path H sig p a t (off+q) v z) (sib sig (off+q) z) → top ≤ 94 →
      ∃ m' top', (rounds (z+1) n q).foldlM (step H c)
          ⟨ptr c off :: 20 :: t :: a :: A :: rest, m, cost, top⟩ =
          some ⟨ptr c off :: 20 :: t :: a :: A :: rest, m', cost + 128*n, top'⟩ ∧
        Inv μ m' t (z+n) (path H sig p a t (off+q) v (z+n)) (sib sig (off+q) (z+n)) ∧
        top' ≤ 94
  | 0, z, m, cost, top, _, _, hI, htop => ⟨m, top, by simp [rounds], hI, htop⟩
  | n+1, z, m, cost, top, hz, ho, hI, htop => by
    have hsplit : rounds (z+1) (n+1) q =
        rnd ⟨96,z+1⟩ (z+1) (push (q + 20*(z+1))) ++ rounds (z+1+1) n q := by
      simp [rounds, List.range'_succ]
    have hI' := rmem_inv H c sig μ p a t v (off+q) z m (ptr c off) (BitVec.ofNat 256 (z+1) <<< 32)
      (BitVec.ofNat 256 (q + 20*(z+1))) hc hμ rfl
      (by rw [ptr_add c off _ (by omega)]; omega) (by omega) hI
    obtain ⟨m', top', hrun, hI'', htop'⟩ := rounds_run H c sig μ p a t v A rest off q hc hμ n
      (z+1) _ (cost + 128) _ (by omega) (by omega) hI' (rtop_le top t (z+1) htop)
    refine ⟨m', top', ?_, ?_, htop'⟩
    · rw [hsplit, fold_app (rndP H c _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)), hrun,
        show cost + 128*(n+1) = cost + 128 + 128*n by ring]
    · rw [show z + (n+1) = z + 1 + n by omega]
      exact hI''

theorem rest_run (H : Hashes Id) (c : Input) (sig : Bytes) (μ : Mem) (p a t v ret : Wd)
    (xs : List Wd) (off q n : ℕ) (hc : Calldata c sig) (hμ : μ 0 10 = (bytes p).take 10)
    (hn : n + 3 < 256) (ho : off + q + 20*(n+3) ≤ 6732) (m : Mem) (cost top : ℕ)
    (hI : Inv μ m t 1 (path H sig p a t (off+q) v 1) (sib sig (off+q) 1)) (htop : top ≤ 94) :
    ∃ m' top', (rounds 2 n q ++ tl (n+2) (n+3) (push (q + 20*(n+2)))).foldlM (step H c)
        ⟨ptr c off :: 20 :: t :: a :: (BitVec.ofNat 256 (n+3) <<< 32) :: ret :: xs, m, cost, top⟩ =
        some ⟨ret :: path H sig p a t (off+q) v (n+3) :: xs, m', cost + 128*n + 199, top'⟩ ∧
      m' 0 10 = μ 0 10 ∧ (∀ k, m' 96 k = μ 96 k) ∧ top' ≤ 94 := by
  obtain ⟨m1, top1, hrun, hI1, htop1⟩ := rounds_run H c sig μ p a t v
    (BitVec.ofNat 256 (n+3) <<< 32) (ret :: xs) off q hc hμ n 1 m cost top (by omega)
    (by omega) hI htop
  rw [show 1 + n = n + 1 by omega] at hI1
  have hI2 : Inv μ (rmem H c m1 (ptr c off) t a (n+2) (BitVec.ofNat 256 (n+2) <<< 32)
      (BitVec.ofNat 256 (q + 20*(n+2)))) t (n+2) (path H sig p a t (off+q) v (n+2))
      (sib sig (off+q) (n+2)) :=
    rmem_inv H c sig μ p a t v (off+q) (n+1) m1 (ptr c off)
      (BitVec.ofNat 256 (n+2) <<< 32) (BitVec.ofNat 256 (q + 20*(n+2))) hc hμ rfl
      (by rw [ptr_add c off _ (by omega)]; omega) (by omega) hI1
  have hfin : hash H (store (rmem H c m1 (ptr c off) t a (n+2) (BitVec.ofNat 256 (n+2) <<< 32)
      (BitVec.ofNat 256 (q + 20*(n+2)))) 10 ((t >>> (n+3) ||| a) ||| (BitVec.ofNat 256 (n+3) <<< 32))
      0 82) = path H sig p a t (off+q) v (n+3) := by
    have := hash_inv H sig μ _ p a t v (BitVec.ofNat 256 (n+3) <<< 32) (off+q) (n+2) hμ rfl hI2
    rwa [addr, BitVec.or_comm a] at this
  obtain ⟨h0, h96, -⟩ := hI2
  refine ⟨store (rmem H c m1 (ptr c off) t a (n+2) (BitVec.ofNat 256 (n+2) <<< 32)
      (BitVec.ofNat 256 (q + 20*(n+2)))) 10 ((t >>> (n+3) ||| a) ||| (BitVec.ofNat 256 (n+3) <<< 32)),
    max (max (rtop top1 (X t (n+2))) 42) 82, ?_, ?_, ?_, ?_⟩
  · rw [fold_app hrun, tlP H c _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega), hfin]
  · rw [store, wout _ _ _ _ _ _ (by omega), h0]
  · intro k
    rw [store, wout _ _ _ _ _ _ (by omega), h96]
  · have := rtop_le top1 t (n+2) htop1
    omega

theorem X_zero (t : Wd) : byte (t &&& 1) K = X t 0 := by
  rw [X, BitVec.ushiftRight_zero]

theorem read62 (μ : Mem) (L w : Wd) :
    store (store μ 42 L) 10 w 0 62 = μ 0 10 ++ bytes w ++ high L := by
  simp [store, write, high, length_bytes]

/-- A path block of height `n+3`: prologue, first round, `n` rounds and the tail. -/
theorem path_gen (H : Hashes Id) (c : Input) (out sig : Bytes) (μ : Mem) (p a t v ret : Wd)
    (xs : List Wd) (off g : ℕ) (b : Block) (pc A n : ℕ) (hf : program pc = some b)
    (hops : b.ops = preP A ++ (rnd ⟨129,0⟩ 1 ⟨129,0⟩ ++
      (rounds 2 n 0 ++ tl (n+2) (n+3) (push (0 + 20*(n+2))))))
    (hlen : b.ops.length ≤ 500) (hex : b.exit = 86)
    (hA : BitVec.ofNat 256 (A % 256^5) = BitVec.ofNat 256 (n+3) <<< 32) (hn : n ≤ 15)
    (hc : Calldata c sig) (hμ : Seed μ p) (ho : off + 20*(n+3) ≤ 6732) (hxs : xs.length ≤ 100)
    (hd : Dest program ret.toNat)
    (k : ∀ ν : Mem, Seed ν p → Run H c out ret.toNat (path H sig p a t off v (n+3) :: xs) ν g) :
    Run H c out pc (v :: t :: ptr c off :: a :: ret :: xs) μ (g + (393 + 128*n)) := by
  have hs : slice c.data (ptr c off).toNat 20 = sib sig (off+0) 0 := by
    rw [ptr_nat c off (by omega), show sigBase c + off = sigBase c + (off+0) + 20*0 by omega]
    exact sib_eq c sig hc (off+0) 0 (by omega)
  have e0 := preP_exec H c A v t (ptr c off) a ret xs μ
  rw [hA, X_zero, hs] at e0
  have hI0 : Inv μ (place μ (X t 0) v (sib sig (off+0) 0)) t 0 (path H sig p a t (off+0) v 0)
      (sib sig (off+0) 0) :=
    place_inv μ μ t v 0 _ (sib_length sig hc.len _ 0 (by omega)) rfl (fun _ => rfl)
  have e1 := rnd_p H c (ptr c off) t a (BitVec.ofNat 256 (n+3) <<< 32) (ret :: xs)
    (place μ (X t 0) v (sib sig (off+0) 0)) 58 (ptop 0 (X t 0))
  have hI1 : Inv μ (rmem H c (place μ (X t 0) v (sib sig (off+0) 0)) (ptr c off) t a 1 0x100000000 20)
      t 1 (path H sig p a t (off+0) v 1) (sib sig (off+0) 1) :=
    rmem_inv H c sig μ p a t v (off+0) 0 _ (ptr c off) 0x100000000 20 hc hμ.1 (by decide)
      (by rw [show (20 : Wd) = BitVec.ofNat 256 20 from rfl, ptr_add c off 20 (by omega)]; omega)
      (by omega) hI0
  obtain ⟨m', top', hrun, h0, h96, htop⟩ := rest_run H c sig μ p a t v ret xs off 0 n hc hμ.1
    (by omega) (by omega) _ (58+128) _ hI1 (rtop_le _ t 1 (ptop_le 0 t 0 (by omega)))
  have body : Body program H c 950 pc (v :: t :: ptr c off :: a :: ret :: xs) μ b
      (ret :: path H sig p a t (off+0) v (n+3) :: xs) m' (58 + 128 + 128*n + 199) top' :=
    ⟨hf, by simp only [List.length_cons]; omega,
      by rw [hops, fold_app e0, fold_app e1, hrun], by omega⟩
  exact .jump body hex hd (by omega) (k m' ⟨h0.trans hμ.1, (h96 10).trans hμ.2⟩)

end PathRun

open PathRun in
theorem opening_run (H : Hashes Id) (c : Input) (out sig : Bytes) (μ : Mem) (p a t ret : Wd)
    (xs : List Wd) (off g : ℕ) (hc : Calldata c sig) (hμ : μ 0 10 = (bytes p).take 10)
    (ho : off+220 ≤ 6732) (hxs : xs.length ≤ 100) (hd : Dest program ret.toNat)
    (k : ∀ ν : Mem, ν 0 10 = μ 0 10 → (∀ n, ν 96 n = μ 96 n) →
      Run H c out ret.toNat (opening H sig p a t off :: xs) ν g) :
    Run H c out 0xa9 (t :: a :: ptr c off :: ret :: xs) μ (g+1363) := by
  have hp : (ptr c off).toNat = sigBase c + off := ptr_nat c off (by omega)
  have hs : slice c.data (ptr c off + 20).toNat 20 = sib sig (off+20) 0 := by
    rw [show (20 : Wd) = BitVec.ofNat 256 20 from rfl, ptr_add c off 20 (by omega),
      show sigBase c + off + 20 = sigBase c + (off+20) + 20*0 by omega]
    exact sib_eq c sig hc (off+20) 0 (by omega)
  have hA : (0xa00000000 : Wd) = BitVec.ofNat 256 (7+3) <<< 32 := by decide
  have e0 := preO_exec H c t a (ptr c off) ret xs μ
  rw [hA, X_zero, hs] at e0
  obtain ⟨v, hvv⟩ : ∃ v, v = hash H (header p (t ||| a) ++ high (load sig off)) := ⟨_, rfl⟩
  have hv : hash H (store (store μ 42 (load c.data (ptr c off).toNat)) 10 (a ||| t) 0 62) =
      path H sig p a t (off+20) v 0 := by
    rw [read62, hμ, hp, hc.loadAt off (by omega), BitVec.or_comm a, hvv]
    rfl
  rw [hv] at e0
  generalize hmb : store (store μ 42 (load c.data (ptr c off).toNat)) 10 (a ||| t) = mb at e0
  have hI0 : Inv μ (place mb (X t 0) (path H sig p a t (off+20) v 0) (sib sig (off+20) 0)) t 0
      (path H sig p a t (off+20) v 0) (sib sig (off+20) 0) :=
    place_inv μ mb t _ 0 _ (sib_length sig hc.len _ 0 (by omega))
      (by rw [← hmb, store, wout _ _ _ _ _ _ (by omega), store, wout _ _ _ _ _ _ (by omega)])
      (fun n => by
        rw [← hmb, store, wout _ _ _ _ _ _ (by omega), store, wout _ _ _ _ _ _ (by omega)])
  have e1 := rnd_o H c (ptr c off) t a (BitVec.ofNat 256 (7+3) <<< 32) (ret :: xs)
    (place mb (X t 0) (path H sig p a t (off+20) v 0) (sib sig (off+20) 0)) 132
    (ptop (max (max (max 0 74) 42) 62) (X t 0))
  have hI1 : Inv μ (rmem H c (place mb (X t 0) (path H sig p a t (off+20) v 0)
      (sib sig (off+20) 0)) (ptr c off) t a 1 0x100000000 40)
      t 1 (path H sig p a t (off+20) v 1) (sib sig (off+20) 1) :=
    rmem_inv H c sig μ p a t v (off+20) 0 _ (ptr c off) 0x100000000 40 hc hμ (by decide)
      (by rw [show (40 : Wd) = BitVec.ofNat 256 40 from rfl, ptr_add c off 40 (by omega)]; omega)
      (by omega) hI0
  obtain ⟨m', top', hrun, h0, h96, htop⟩ := rest_run H c sig μ p a t v ret xs off 20 7 hc hμ
    (by omega) (by omega) _ (132+128) _ hI1
    (rtop_le _ t 1 (ptop_le (max (max (max 0 74) 42) 62) t 0 (by norm_num)))
  have body : Body program H c 950 0xa9 (t :: a :: ptr c off :: ret :: xs) μ ba9
      (ret :: path H sig p a t (off+20) v (7+3) :: xs) m' (132 + 128 + 128*7 + 199) top' :=
    ⟨fetch_a9, by simp only [List.length_cons, len_a9]; omega,
      by rw [ops_a9, fold_app e0, fold_app e1, hrun], by omega⟩
  have hop : opening H sig p a t off = path H sig p a t (off+20) v (7+3) := by
    rw [hvv]
    rfl
  rw [hop] at k
  exact .jump body rfl hd (by omega) (k m' h0 h96)

open PathRun in
theorem path5_run (H : Hashes Id) (c : Input) (out sig : Bytes) (μ : Mem) (p a t v ret : Wd)
    (xs : List Wd) (off g : ℕ) (hc : Calldata c sig) (hμ : Seed μ p) (ho : off+100 ≤ 6732)
    (hxs : xs.length ≤ 100) (hd : Dest program ret.toNat)
    (k : ∀ ν : Mem, Seed ν p → Run H c out ret.toNat (path H sig p a t off v 5 :: xs) ν g) :
    Run H c out 0x238a (v :: t :: ptr c off :: a :: ret :: xs) μ (g+649) :=
  path_gen H c out sig μ p a t v ret xs off g b238a 0x238a 0x500000000 2 fetch_238a ops_238a
    (by rw [len_238a]; omega) rfl (by decide) (by omega) hc hμ (by omega) hxs hd k

open PathRun in
theorem path18_run (H : Hashes Id) (c : Input) (out sig : Bytes) (μ : Mem) (p a t v ret : Wd)
    (xs : List Wd) (off g : ℕ) (hc : Calldata c sig) (hμ : Seed μ p) (ho : off+360 ≤ 6732)
    (hxs : xs.length ≤ 100) (hd : Dest program ret.toNat)
    (k : ∀ ν : Mem, Seed ν p → Run H c out ret.toNat (path H sig p a t off v 18 :: xs) ν g) :
    Run H c out 0x24e8 (v :: t :: ptr c off :: a :: ret :: xs) μ (g+2313) :=
  path_gen H c out sig μ p a t v ret xs off g b24e8 0x24e8 0x1200000000 15 fetch_24e8 ops_24e8
    (by rw [len_24e8]; omega) rfl (by decide) (by omega) hc hμ (by omega) hxs hd k

end leanSphincs.Evm
