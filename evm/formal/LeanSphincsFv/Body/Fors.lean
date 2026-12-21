module

public import LeanSphincsFv.Body.Climb

/-!
# The FORS trees

- Tree `c` takes its index from 10 bits of the digest, hashes the opened secret, climbs nine
  levels, hashes the top level, and stores its root 20 bytes after the root of tree `c - 1`.
- Through the trees, memory holds `P` at 0 and at 0x60, the address of the FORS key at 0x6a, and
  the roots so far from 0x8a.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

/-- The index of tree `c`: its number in the high bits, then 10 bits of the digest. -/
abbrev forsT (hm : U256) (c : Nat) : U256 :=
  bitwiseOr (BitVec.ofNat 256 (c * 1024))
    (bitwiseAnd 1023#256 (bitwiseShr (BitVec.ofNat 256 (256 - 10 * (c + 1))) hm))

/-- The hash of the opened secret of tree `c`, at the index of the tree. -/
abbrev forsLeafW (data : ByteArray) (P base hm : U256) (c : Nat) : U256 :=
  keccak (P10 P ++ (wordBytes (bitwiseOr (forsT hm c) base) ++ sibBytes data (0x158 + 220 * c)))

/-- The last level of a tree, under an address with no index: the parent of `h` at `t`. -/
def lastW (data : ByteArray) (P adrs : U256) (off : Nat) (t h : U256) : U256 :=
  keccak (P10 P ++ (wordBytes adrs ++
    (if bitwiseAnd t 1#256 = 0 then top20 h ++ sibBytes data off
      else sibBytes data off ++ top20 h)))

/-- The last level of a left child hashes the node, then the sibling. -/
theorem lastW_of_zero {data : ByteArray} {P adrs t h : U256} {off : Nat}
    (hb : bitwiseAnd t 1#256 = 0) :
    lastW data P adrs off t h = keccak (P10 P ++ (wordBytes adrs ++ (top20 h ++ sibBytes data off))) := by
  rw [lastW, ite_eq_left hb]

/-- The last level of a right child hashes the sibling, then the node. -/
theorem lastW_of_ne {data : ByteArray} {P adrs t h : U256} {off : Nat}
    (hb : ¬bitwiseAnd t 1#256 = 0) :
    lastW data P adrs off t h = keccak (P10 P ++ (wordBytes adrs ++ (sibBytes data off ++ top20 h))) := by
  rw [lastW, ite_eq_right hb]

/-- The size of memory before tree `c`, and after the trees for `c = 17`. -/
def forsSize : Nat → Nat
  | 0 => 0xa0
  | 1 => 0xc0
  | 2 => 0xc0
  | 3 => 0xe0
  | 4 => 0x100
  | 5 => 0x100
  | 6 => 0x120
  | 7 => 0x140
  | 8 => 0x140
  | 9 => 0x160
  | 10 => 0x160
  | 11 => 0x180
  | 12 => 0x1a0
  | 13 => 0x1a0
  | 14 => 0x1c0
  | 15 => 0x1e0
  | 16 => 0x1e0
  | _ => 0x200

/-- The gas of the index and the opened secret of tree `c`: tree 0 pushes its number with PUSH0. -/
def headGas (c : Nat) : Nat := if c = 0 then 94 else 95

/-- The gas of the top level of tree `c` and of the store of its root, with the growth of memory. -/
def topGas (c : Nat) (t : U256) : Nat :=
  (if bitwiseAnd t 1#256 = 0 then 120 else 117) + 3 * ((forsSize (c + 1) - forsSize c) / 32)

/-- The gas of the top of a tree is at least 117 and at most 123. -/
theorem topGas_bounds (c : Nat) (t : U256) : 117 ≤ topGas c t ∧ topGas c t ≤ 123 := by
  unfold topGas
  rcases (by omega : c < 17 ∨ 17 ≤ c) with hc | hc
  · interval_cases c <;> simp only [forsSize] <;> split <;> omega
  · have h1 : forsSize (c + 1) = 0x200 := by
      unfold forsSize; split <;> omega
    have h2 : forsSize c = 0x200 := by
      unfold forsSize; split <;> omega
    rw [h1, h2]
    split <;> omega

/-- The facts that the trees keep: the roots so far, the address of the key, and `P` at 0x60. -/
abbrev forsFacts {fork : Fork} (message : Message fork) (R : ByteArray) : List (Nat × ByteArray) :=
  [(0x8a, R), (0x6a, wordBytes (rootsAdrsW message)), (0x60, P10 (pRaw message))]

/-- The two writes of the head of a tree keep the facts apart from 0x0a to 0x4a. -/
theorem flatMap_head {F : List (Nat × ByteArray)} (hF : ∀ f ∈ F, Apart 10 84 f = true) :
    List.flatMap (outside 10 32) (List.flatMap (outside 42 32) F) = F := by
  rw [flatMap_outside fun f hf => apart_of_apart (hF f hf) (by omega) (by omega),
    flatMap_outside fun f hf => apart_of_apart (hF f hf) (by omega) (by omega)]

/-- The facts of a list are facts of the list after two more. -/
theorem mem_cons2 {a b : Nat × ByteArray} {L : List (Nat × ByteArray)} :
    ∀ f ∈ L, f ∈ a :: b :: L :=
  fun _ hf => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf)

/-- A word stored right after some bytes extends them by its 20 high bytes. -/
theorem Known.append_top20 {fork : Fork} {code : ByteArray} {message : Message fork} {pc : Nat}
    {stack : List U256} {size gas : Nat} {state : TransactionState} {substate : Substate}
    {returnData : ByteArray} {evm : Evm fork Nat} {facts : List (Nat × ByteArray)} {s : Nat}
    {R : ByteArray} {w : U256}
    (h : Known code message pc stack size facts gas state substate returnData evm)
    (hw : (s + R.size, wordBytes w) ∈ facts) (hR : (s, R) ∈ facts) :
    Known code message pc stack size ((s, R ++ top20 w) :: facts) gas state substate returnData
      evm := by
  have h1 := h.read hw (offset := 0) (length := 20) (by rw [size_wordBytes]; omega)
  rw [Nat.add_zero] at h1
  exact (h1.join (List.mem_cons_of_mem _ hR) List.mem_cons_self).mono fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hf
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf)

variable {fork : Fork}

/-- The root of tree `c` of a call. -/
def forsRootW (message : Message fork) (c : Nat) : U256 :=
  lastW message.calldata (pRaw message)
    (bitwiseOr (BitVec.ofNat 256 (10 * 2 ^ 32 + c)) (forsBaseW message)) (0x16c + 220 * c + 180)
    (shrN 9 (forsT (hmsgW message) c))
    (nodeW message.calldata (pRaw message) (forsBaseW message) (0x16c + 220 * c)
      (forsT (hmsgW message) c)
      (forsLeafW message.calldata (pRaw message) (forsBaseW message) (hmsgW message) c) 9)

/-- The gas of tree `c` of a call. -/
def forsGas (message : Message fork) (c : Nat) : Nat :=
  headGas c + climbGas (forsT (hmsgW message) c) 9 + topGas c (shrN 9 (forsT (hmsgW message) c))

/-- The roots of the first `c` trees, 20 bytes each. -/
def forsRoots (message : Message fork) : Nat → ByteArray
  | 0 => .empty
  | c + 1 => forsRoots message c ++ top20 (forsRootW message c)

/-- The roots of the first `c` trees have 20 bytes each. -/
theorem size_forsRoots (message : Message fork) : ∀ c, (forsRoots message c).size = 20 * c
  | 0 => rfl
  | c + 1 => by
    rw [forsRoots, ByteArray.size_append, size_forsRoots message c, size_memoryReadBytes
      (by rw [size_wordBytes]; omega)]
    omega

/-- The facts that the trees keep are apart from the scratch memory of a level. -/
theorem apart_forsFacts (message : Message fork) (R : ByteArray) :
    ∀ f ∈ forsFacts message R, Apart 10 84 f = true := by
  intro f hf
  simp only [forsFacts, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> simp [Apart]

end LeanSphincsFv
