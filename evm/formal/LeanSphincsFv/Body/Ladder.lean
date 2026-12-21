module

public import LeanSphincsFv.Body.Fors

/-!
# The ladder of the chains

- A chain of the one-time key calls `wots_chain` with its digit `d`, its start and a return label.
- The ladder jumps, through a table in a PUSH32 word and the program counter, to rung `d`, then
  falls through the rungs `d` to 14, each one hash of the chain, and returns at rung 15.
- Memory holds `P` at 0 and the 31 bytes of the address of the chain from 0x0a, before the step.
-/

@[expose] public section

namespace LeanSphincsFv

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

/-- One hash of a chain: `P`, the address `A` of the chain with the step `j`, and the value. -/
def stepW (P : U256) (A : ByteArray) (j : Nat) (v : U256) : U256 :=
  keccak (P10 P ++ (A ++ (⟨#[UInt8.ofNat j]⟩ ++ top20 v)))

/-- The end of a chain from rung `j`: the hashes of the steps `j` to 14. -/
def ladderW (P : U256) (A : ByteArray) (j : Nat) (v : U256) : U256 :=
  (List.range' j (15 - j)).foldl (fun v k => stepW P A k v) v

/-- The gas of rung `j`: rung 0 pushes its step with PUSH0. -/
def rungGas (j : Nat) : Nat := if j = 0 then 62 else 63

/-- The gas from rung `j` to the return: the rungs `j` to 14, then rung 15. -/
def ladderTailGas (j : Nat) : Nat := ((List.range' j (15 - j)).map rungGas).sum + 12

/-- The gas of a chain of digit `d` from `wots_chain`: the jump to rung `d`, then the rungs. -/
def ladderGas (d : Nat) : Nat := 23 + ladderTailGas d

/-- The word of the jump table: rung `d` is `rel d` bytes after the PC of the ladder. -/
abbrev TABLE : U256 :=
  1383635611691553511887782063451144860759773710137548504400201273471253086208#256

/-- The offset of rung `d` from the PC of the ladder. -/
def rel : Nat → Nat
  | 0 => 3
  | 1 => 15
  | 2 => 28
  | 3 => 41
  | 4 => 54
  | 5 => 67
  | 6 => 80
  | 7 => 93
  | 8 => 106
  | 9 => 119
  | 10 => 132
  | 11 => 145
  | 12 => 158
  | 13 => 171
  | 14 => 184
  | 15 => 197
  | _ => 0

/-- Byte `d` of the table is the offset of rung `d`. -/
theorem getByte_TABLE {d : Nat} (hd : d < 16) :
    getByte (BitVec.ofNat 256 d) TABLE = BitVec.ofNat 256 (rel d) := by
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The read of the input of a hash of a chain: `P`, the address, the step and the value. -/
theorem readFacts_rung {P v : U256} {A : ByteArray} {b : UInt8} {F : List (Nat × ByteArray)}
    (hA : A.size = 31) :
    readFacts ((42, wordBytes v) :: (41, ⟨#[b]⟩) :: (0, P10 P) :: (10, A) :: F) 0 62 =
      some (P10 P ++ (A ++ (⟨#[b]⟩ ++ memoryReadBytes (wordBytes v) 0 20))) := by
  sp_readA [hA, size_P10]

/-- The two writes of a rung keep the facts apart from 0x29 to 0x4a. -/
theorem flatMap_rung {F : List (Nat × ByteArray)} (hF : ∀ f ∈ F, Apart 41 33 f = true) :
    List.flatMap (outside 42 32) (List.flatMap (outside 41 1) F) = F := by
  rw [flatMap_outside fun f hf => apart_of_apart (hF f hf) (by omega) (by omega),
    flatMap_outside fun f hf => apart_of_apart (hF f hf) (by omega) (by omega)]

variable {fork : Fork} {message : Message fork} {state : TransactionState} {substate : Substate}
  {returnData : ByteArray}

set_option maxHeartbeats 40000000 in
/-- **Rung `j`**: one hash of the chain, at step `j`. -/
theorem rung (hfork : .shapella ≤ fork) {j : Nat} (hj : j < 15) {v ret P : U256} {S : List U256}
    {A : ByteArray} {F : List (Nat × ByteArray)} {size gas : Nat} (hA : A.size = 31)
    (hF : ∀ f ∈ F, Apart 41 33 f = true) (hsize : 0x60 ≤ size) (hS : S.length ≤ 64)
    (hgas : rungGas j ≤ gas) :
    Hoare fork (Known CODE message (Layout.wotsS j) (v :: ret :: S) size
        ((0, P10 P) :: (0x0a, A) :: F) gas state substate returnData)
      (Known CODE message (Layout.wotsS (j + 1)) (stepW P A j v :: ret :: S) size
        ((0, P10 P) :: (0x0a, A) :: F) (gas - rungGas j) state substate returnData) := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [rungGas, Nat.reduceEqDiff, ↓reduceIte] at hgas ⊢
    sp_layout
    iterate 8 sp_stepK [hA]
    refine Triple.seq (keccak256_known_read (by sp_code) (by sp_code) (readFacts_rung hA)
      (by evm_mem; omega)) ?_
    evm_tidyK
    rw [flatMap_rung hF]
    exact Triple.of_imp fun _ h => h.mono mem_cons2

/-- Rung 15 returns the end of the chain to the label below it on the stack. -/
theorem rungLast (_hfork : .shapella ≤ fork) {v ret : U256} {S : List U256}
    {facts : List (Nat × ByteArray)} {size gas : Nat}
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true) (hgas : 12 ≤ gas) :
    Hoare fork (Known CODE message (Layout.wotsS 15) (v :: ret :: S) size facts gas state substate
        returnData)
      (Known CODE message ret.toNat (v :: S) size facts (gas - 12) state substate returnData) := by
  sp_layout
  iterate 3 sp_stepK
  exact Triple.of_imp fun _ h => h

/-- The chain from rung `j` is one hash, then the chain from rung `j + 1`. -/
theorem ladderW_succ {P : U256} {A : ByteArray} {j : Nat} (hj : j < 15) (v : U256) :
    ladderW P A j v = ladderW P A (j + 1) (stepW P A j v) := by
  unfold ladderW
  rw [show 15 - j = (15 - (j + 1)) + 1 by omega, List.range'_succ, List.foldl_cons]

/-- The gas from rung `j` is its gas, then the gas from rung `j + 1`. -/
theorem ladderTailGas_succ {j : Nat} (hj : j < 15) :
    ladderTailGas j = rungGas j + ladderTailGas (j + 1) := by
  unfold ladderTailGas
  rw [show 15 - j = (15 - (j + 1)) + 1 by omega, List.range'_succ, List.map_cons, List.sum_cons]
  omega

/-- **The ladder from rung `j`**: the hashes of the steps `j` to 14, then the return. -/
theorem ladderFrom (hfork : .shapella ≤ fork) {ret P : U256} {S : List U256} {A : ByteArray}
    {F : List (Nat × ByteArray)} {size : Nat} (hA : A.size = 31)
    (hF : ∀ f ∈ F, Apart 41 33 f = true) (hsize : 0x60 ≤ size) (hS : S.length ≤ 64)
    (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true) :
    ∀ j, j ≤ 15 → ∀ (v : U256) (gas : Nat), ladderTailGas j ≤ gas →
      Hoare fork (Known CODE message (Layout.wotsS j) (v :: ret :: S) size
          ((0, P10 P) :: (0x0a, A) :: F) gas state substate returnData)
        (Known CODE message ret.toNat (ladderW P A j v :: S) size
          ((0, P10 P) :: (0x0a, A) :: F) (gas - ladderTailGas j) state substate returnData)
  | j, hj, v, gas, hgas => by
    by_cases h15 : j = 15
    · subst h15
      have hl : ladderW P A 15 v = v := rfl
      rw [hl, show ladderTailGas 15 = 12 from rfl] at *
      exact rungLast hfork hret hgas
    · have hr := ladderTailGas_succ (j := j) (by omega)
      have hrg : rungGas j ≤ 63 := by unfold rungGas; split <;> omega
      refine Triple.seq (rung hfork (j := j) (by omega) hA hF hsize hS (by omega)) ?_
      have ih := ladderFrom (P := P) hfork hA hF hsize hS hret (j + 1) (by omega) (stepW P A j v)
        (gas - rungGas j) (by omega)
      rw [ladderW_succ (by omega) v]
      exact ih.consequence (fun _ h => h) fun _ h => Known.gas_eq (by omega) h
  termination_by j => 15 - j

set_option maxHeartbeats 40000000 in
/-- The jump of a chain of digit `d` from `wots_chain` to rung `d`, through the table. -/
theorem ladderJump (_hfork : .shapella ≤ fork) {d : Nat} (hd : d < 16) {v ret : U256}
    {S : List U256} {facts : List (Nat × ByteArray)} {size gas : Nat} (hS : S.length ≤ 64)
    (hgas : 23 ≤ gas) :
    Hoare fork (Known CODE message Layout.wots_chain (BitVec.ofNat 256 d :: v :: ret :: S) size
        facts gas state substate returnData)
      (Known CODE message (Layout.wotsS d) (v :: ret :: S) size facts (gas - 23) state substate
        returnData) := by
  have ht := getByte_TABLE hd
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [rel] at ht
    sp_layout
    iterate 7 sp_stepK [ht]
    exact Triple.of_imp fun _ h => h

/-- **The ladder.** A chain of digit `d` from `wots_chain` hashes its steps `d` to 14, and returns
the end of the chain to its label. -/
theorem ladder (hfork : .shapella ≤ fork) {d : Nat} (hd : d < 16) {v ret P : U256}
    {S : List U256} {A : ByteArray} {F : List (Nat × ByteArray)} {size gas : Nat}
    (hA : A.size = 31) (hF : ∀ f ∈ F, Apart 41 33 f = true) (hsize : 0x60 ≤ size)
    (hS : S.length ≤ 64) (hret : isValidJumpDest (validJumpDestinations CODE) ret.toNat = true)
    (hgas : ladderGas d ≤ gas) :
    Hoare fork (Known CODE message Layout.wots_chain (BitVec.ofNat 256 d :: v :: ret :: S) size
        ((0, P10 P) :: (0x0a, A) :: F) gas state substate returnData)
      (Known CODE message ret.toNat (ladderW P A d v :: S) size ((0, P10 P) :: (0x0a, A) :: F)
        (gas - ladderGas d) state substate returnData) := by
  unfold ladderGas at hgas ⊢
  refine Triple.seq (ladderJump hfork hd hS (by omega)) ?_
  exact (ladderFrom hfork hA hF hsize hS hret d (by omega) v _ (by omega)).consequence
    (fun _ h => h) fun _ h => Known.gas_eq (by omega) h

end LeanSphincsFv
