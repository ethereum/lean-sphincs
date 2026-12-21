module

public import LeanSphincsFv.Body.Digest

/-!
# A level of a Merkle tree

- Each level of a FORS tree and of a path of the hypertree is one copy of `%merkle_level`.
- The code orders the node and the sibling by the low bit of the index, hashes `P`, the address
  of the parent and the two children, and halves the index.
- The level writes memory from 0x0a to 0x5e only, so it keeps every fact apart from that range.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

/-- The 20 bytes of the calldata at `off`, as the high bytes of the word that the code loads. -/
abbrev sibBytes (data : ByteArray) (off : Nat) : ByteArray :=
  memoryReadBytes (wordBytes (loadWord data off 32)) 0 20

/-- The 20 high bytes of a word. -/
abbrev top20 (w : U256) : ByteArray := memoryReadBytes (wordBytes w) 0 20

/-- The address word of the parent: the base, the height `z` and the index of the parent. -/
abbrev levelAdrs (base : U256) (z : Nat) (t : U256) : U256 :=
  bitwiseOr (bitwiseShr 1#256 t) (bitwiseOr (BitVec.ofNat 256 (z * 2 ^ 32)) base)

/-- One level: the parent of the node `h` at the index `t`, with the sibling at `off`. -/
def levelW (data : ByteArray) (P base : U256) (z off : Nat) (t h : U256) : U256 :=
  keccak (P10 P ++ (wordBytes (levelAdrs base z t) ++
    (if bitwiseAnd t 1#256 = 0 then top20 h ++ sibBytes data off
      else sibBytes data off ++ top20 h)))

/-- The gas of a level: the swap of a left child costs 3 more. -/
def levelGas (t : U256) : Nat := if bitwiseAnd t 1#256 = 0 then 124 else 121

/-- A fact apart from a range is apart from any range within it. -/
theorem apart_of_apart {s l s' l' : Nat} {f : Nat × ByteArray} (h : Apart s l f = true)
    (hs : s ≤ s') (hl : s' + l' ≤ s + l) : Apart s' l' f = true := by
  simp only [Apart, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  omega

/-- The three writes of a level keep the facts apart from 0x0a to 0x5e. -/
theorem flatMap_level {F : List (Nat × ByteArray)} (hF : ∀ f ∈ F, Apart 10 84 f = true) :
    List.flatMap (outside 10 32) (List.flatMap (outside 62 32) (List.flatMap (outside 42 32) F)) =
      F := by
  rw [flatMap_outside fun f hf => apart_of_apart (hF f hf) (by omega) (by omega),
    flatMap_outside fun f hf => apart_of_apart (hF f hf) (by omega) (by omega),
    flatMap_outside fun f hf => apart_of_apart (hF f hf) (by omega) (by omega)]

/-- A level of a left child hashes the node, then the sibling. -/
theorem levelW_of_zero {data : ByteArray} {P base t h : U256} {z off : Nat}
    (hb : bitwiseAnd t 1#256 = 0) :
    levelW data P base z off t h =
      keccak (P10 P ++ (wordBytes (levelAdrs base z t) ++ (top20 h ++ sibBytes data off))) := by
  rw [levelW, ite_eq_left hb]

/-- A level of a right child hashes the sibling, then the node. -/
theorem levelW_of_ne {data : ByteArray} {P base t h : U256} {z off : Nat}
    (hb : ¬bitwiseAnd t 1#256 = 0) :
    levelW data P base z off t h =
      keccak (P10 P ++ (wordBytes (levelAdrs base z t) ++ (sibBytes data off ++ top20 h))) := by
  rw [levelW, ite_eq_right hb]

/-- The facts of a list are facts of the list after three more. -/
theorem mem_cons3 {a b c : Nat × ByteArray} {L : List (Nat × ByteArray)} :
    ∀ f ∈ L, f ∈ a :: b :: c :: L :=
  fun _ hf => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf))

/-- The gas of a level of a left child. -/
theorem levelGas_of_zero {t : U256} (hb : bitwiseAnd t 1#256 = 0) : levelGas t = 124 := by
  rw [levelGas, ite_eq_left hb]

/-- The gas of a level of a right child. -/
theorem levelGas_of_ne {t : U256} (hb : ¬bitwiseAnd t 1#256 = 0) : levelGas t = 121 := by
  rw [levelGas, ite_eq_right hb]

/-- The gas of a level is at least 121. -/
theorem levelGas_ge (t : U256) : 121 ≤ levelGas t := by
  unfold levelGas
  split <;> omega

/-- The gas of a level is at most 124. -/
theorem levelGas_le (t : U256) : levelGas t ≤ 124 := by
  unfold levelGas
  split <;> omega

set_option hygiene false in
/-- The steps of one level at a known position, in both orders of the children.

It names the node `h`, the index `t`, and the facts apart from the level `hF`. -/
macro "level_steps" : tactic => `(tactic|
  (by_cases hb : bitwiseAnd t 1#256 = 0
   · rw [levelW_of_zero hb, levelGas_of_zero hb]
     iterate 25 sp_stepK
     rw [flatMap_level hF]
     exact Triple.of_imp fun _ h => h.mono mem_cons3
   · rw [levelW_of_ne hb, levelGas_of_ne hb]
     iterate 24 sp_stepK
     rw [flatMap_level hF]
     exact Triple.of_imp fun _ h => h.mono mem_cons3))

end LeanSphincsFv
