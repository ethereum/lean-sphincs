module

public import Proof.Geas.LadderDigit
import Proof.Evm.Reduction

@[expose] public section
namespace leanSphincs.Evm.Geas.Ladder
open Spec

def prepare (m : Mem) (i : ℕ) := if i = 0 then m else store8 m 37 (BitVec.ofNat 256 i)

def charge (i : ℕ) := if i = 0 then 26 else 35

private theorem lit (n w : ℕ) (hn : n < 256^w) (hw : w ≤ 2) :
    (BitVec.ofNat 256 (n % 256^w)).toNat = n := by
  have : n < 256^2 := hn.trans_le (Nat.pow_le_pow_right (by decide) hw)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

private theorem enter_exec (H : Hashes Id) (c : Input) (m : Mem) (d : Wd)
    (xs : List Wd) (i : ℕ) (hi : i < 40) :
    (enterOps i).foldlM (straight H c) ⟨hot d ++ xs,m,0,0⟩ = some
      ⟨dest d i :: word (prepare m i (960+20*i) 32) :: (hot d ++ xs),
       prepare m i, charge i, 960+20*i+32⟩ := by
  by_cases hz : i = 0
  · subst i; block_rfl
  let x := (BitVec.ofNat 256 ((960+20*i) % 256^2)).toNat
  let u := store8 m 37 (BitVec.ofNat 256 (i%256))
  have exec : (enterOps i).foldlM (straight H c) ⟨hot d ++ xs,m,0,0⟩ = some
      ⟨(BitVec.ofNat 256 (origin i) + byte (byte (BitVec.ofNat 256 ((12+i/2)%256))
        (laneWord d i)) table) :: word (u x 32) :: (hot d ++ xs), u, 35, max 38 (x+32)⟩ := by
    unfold enterOps laneWord
    rw [ite_eq_right hz]
    split <;> block_rfl
  have hu : u = prepare m i := by
    unfold u prepare
    rw [ite_eq_right hz, Nat.mod_eq_of_lt (by omega)]
  have hx : x = 960+20*i := lit _ 2 (by omega) le_rfl
  rw [exec, hu, hx, Nat.max_eq_right (by omega), Nat.mod_eq_of_lt (by omega),
    charge, ite_eq_right hz]
  rfl

theorem enter (H : Hashes Id) (c : Input) (m : Mem) (d : Wd)
    (xs : List Wd) (room : xs.length ≤ 10) (i : ℕ) (hi : i < 40) :
    Steps H c (start i) (hot d ++ xs) m (rung i (nibble d i))
      (word (prepare m i (960+20*i) 32) :: (hot d ++ xs)) (prepare m i) (charge i + 8) := by
  rw [← dest_nat d i hi]
  refine .jump (body (fetch_enter i hi) ?_ (enter_exec H c m d xs i hi) ?_) ?_
  · simp only [List.length_append, enterOps, hot, List.length_cons, List.length_nil]
    split <;> simp only [List.length_cons, List.length_nil] <;> omega
  · unfold limit; omega
  · rw [dest_nat d i hi]; exact valid i _ hi (nibble_lt d i)

def scratch (m : Mem) (j : ℕ) (v : Wd) := store (store8 m 41 (BitVec.ofNat 256 j)) 42 v

theorem one_hash (H : Hashes Id) (c : Input) (m : Mem) (d v : Wd)
    (xs : List Wd) (room : xs.length ≤ 10) (i j : ℕ) (hi : i < 40) (hj : j < 15) :
    Steps H c (rung i j) (v :: (hot d ++ xs)) m (rung i (j+1))
      (hash H (scratch m j v 0 62) :: (hot d ++ xs)) (scratch m j v) 63 := by
  refine .more (.line (body (top := 74) (fee := if j = 0 then 62 else 63)
    (fetch_hash i j hi hj) ?_ ?_ (by decide))) (by split <;> decide)
  · simp only [List.length_append, hashOps, hot, List.length_cons, List.length_nil]; omega
  · by_cases hz : j = 0
    · subst j; block_rfl
    · have h : (hashOps j).foldlM (straight H c) ⟨v :: (hot d ++ xs),m,0,0⟩ = some
          ⟨hash H (scratch m (j%256) v 0 62) :: (hot d ++ xs), scratch m (j%256) v,63,74⟩ := by
        rw [hashOps, ite_eq_right hz]
        block_rfl
      rw [h, Nat.mod_eq_of_lt (by omega), ite_eq_right hz]

theorem leave (H : Hashes Id) (c : Input) (m : Mem) (d v : Wd)
    (xs : List Wd) (room : xs.length ≤ 10) (i : ℕ) (hi : i < 40) :
    Steps H c (rung i 15) (v :: (hot d ++ xs)) m (start (i+1))
      (hot d ++ xs) (store m (138+20*i) v) 7 := by
  refine .line (body (top := 138+20*i+32) (fetch_exit i hi) ?_ ?_ (by unfold limit; omega))
  · simp only [List.length_append, exitOps, hot, List.length_cons, List.length_nil]; omega
  · let w := if i < 6 then 1 else 2
    let x := (BitVec.ofNat 256 ((138+20*i) % 256^w)).toNat
    have hx : x = 138+20*i := by
      apply lit
      · unfold w; split <;> omega
      · unfold w; split <;> decide
    have exec : (exitOps i).foldlM (straight H c) ⟨v :: (hot d ++ xs),m,0,0⟩ = some
        ⟨hot d ++ xs, store m x v,7,max 0 (x+32)⟩ := by
      unfold exitOps x w
      split <;> block_rfl
    rw [exec, hx, Nat.zero_max]

end leanSphincs.Evm.Geas.Ladder
