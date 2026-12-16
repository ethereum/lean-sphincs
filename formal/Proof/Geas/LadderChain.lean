module

public import Proof.Geas.LadderOps

@[expose] public section
namespace leanSphincs.Evm.Geas.Ladder
open Spec

theorem write_off (m : Mem) (b size : ℕ) (data : Bytes) (x n : ℕ)
    (h : x+n ≤ b ∨ b+size ≤ x) : write m b size data x n = m x n := by
  unfold write
  rw [ite_eq_left (by simpa using h)]

private theorem scratch_off (m : Mem) (j : ℕ) (v : Wd) (x n : ℕ)
    (h : x+n ≤ 41 ∨ 74 ≤ x) : scratch m j v x n = m x n := by
  unfold scratch store store8
  rw [write_off _ _ _ _ _ _ (by omega), write_off _ _ _ _ _ _ (by omega)]

private theorem scratch_read (m : Mem) (j : ℕ) (hj : j < 15) (v : Wd) :
    scratch m j v 0 62 = m 0 41 ++ [UInt8.ofNat j] ++ high v := by
  change (m 0 41 ++ [UInt8.ofNat (BitVec.ofNat 256 j).toNat] ++ []) ++
    ((bytes v).drop 0).take 20 ++ [] = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), List.append_nil, List.append_nil,
    List.drop_zero]
  rfl

private theorem links_step (H : Hashes Id) (hdr : Bytes) (v : Wd) (j : ℕ) (hj : j < 15) :
    links H hdr v j = links H hdr (hash H (hdr ++ [UInt8.ofNat j] ++ high v)) (j+1) := by
  rw [links, links, show 15-j = 15-(j+1)+1 by omega, List.range'_succ, List.foldl_cons]

/-- The last MLOAD can extend past the copy, so only the high 20 bytes are
related to the specification, including the zero-hash path through rung 15. -/
private theorem hashes (H : Hashes Id) (c : Input) (d : Wd) (xs : List Wd)
    (room : xs.length ≤ 10) (i : ℕ) (hi : i < 40) (m : Mem) (v ref : Wd)
    (hv : high v = high ref) (j k : ℕ) (hk : j+k = 15) :
    ∃ (u : Mem) (w : Wd), Steps H c (rung i j) (v :: (hot d ++ xs)) m
      (rung i 15) (w :: (hot d ++ xs)) u (63*k) ∧
      high w = high (links H (m 0 41) ref j) ∧
      ∀ x n, x+n ≤ 41 ∨ 74 ≤ x → u x n = m x n := by
  induction k generalizing m v ref j with
  | zero =>
    obtain rfl : j = 15 := by omega
    exact ⟨m,v,.refl,hv,fun _ _ _ => rfl⟩
  | succ k ih =>
    have hj : j < 15 := by omega
    have h := one_hash H c m d v xs room i j hi hj
    have hs := scratch_off m j v
    rw [scratch_read m j hj, hv] at h
    obtain ⟨u,w,run,hw,frame⟩ := ih (scratch m j v)
      (hash H (m 0 41 ++ [UInt8.ofNat j] ++ high ref)) _ rfl (j+1) (by omega)
    rw [hs 0 41 (by decide), ← links_step H _ _ j hj] at hw
    exact ⟨u,w,(h.trans run).more (by omega),hw,
      fun x n hx => (frame x n hx).trans (hs x n hx)⟩

def Keeps (m u : Mem) : Prop :=
  ∀ x n, x+n ≤ 37 ∨ (38 ≤ x ∧ x+n ≤ 41) ∨ 74 ≤ x → u x n = m x n

private theorem prepare_off (m : Mem) (i : ℕ) : Keeps m (prepare m i) := by
  intro x n h
  unfold prepare
  split
  · rfl
  · exact write_off _ _ _ _ _ _ (by omega)

private theorem prepare_read (m : Mem) (p a : Wd) (i : ℕ) (hi : i < 40)
    (left : m 0 37 = (header p a).take 37) (right : m 38 3 = [0,0,0])
    (init : i = 0 → m 0 41 = (header p a).take 37 ++ [0,0,0,0]) :
    prepare m i 0 41 = (header p a).take 37 ++ [UInt8.ofNat i,0,0,0] := by
  unfold prepare
  split
  · next hz => subst i; exact init rfl
  · change m 0 37 ++ [UInt8.ofNat (BitVec.ofNat 256 i).toNat] ++ m 38 3 = _
    rw [left, right, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), List.append_assoc]
    rfl

theorem chain (H : Hashes Id) (c : Input) (p a d : Wd) (xs : List Wd)
    (room : xs.length ≤ 10) (i : ℕ) (hi : i < 40) (m : Mem) (ref : Wd)
    (left : m 0 37 = (header p a).take 37) (right : m 38 3 = [0,0,0])
    (init : i = 0 → m 0 41 = (header p a).take 37 ++ [0,0,0,0])
    (buf : high (word (m (960+20*i) 32)) = high ref) :
    ∃ (u : Mem) (w : Wd), Steps H c (start i) (hot d ++ xs) m
      (start (i+1)) (hot d ++ xs) (store u (138+20*i) w)
      (charge i + 8 + 63*(15-nibble d i) + 7) ∧
      high w = high (links H ((header p a).take 37 ++ [UInt8.ofNat i,0,0,0]) ref (nibble d i)) ∧
      Keeps m u := by
  have hp := prepare_off m i
  have hv : high (word (prepare m i (960+20*i) 32)) = high ref := by
    rw [hp _ _ (by omega), buf]
  have hj := nibble_lt d i
  obtain ⟨u,w,run,hw,frame⟩ := hashes H c d xs room i hi (prepare m i) _ ref hv
    (nibble d i) (15-nibble d i) (by omega)
  rw [prepare_read m p a i hi left right init] at hw
  exact ⟨u,w,((enter H c m d xs room i hi).trans run).trans (leave H c u d w xs room i hi),
    hw, fun x n hx => (frame x n (by omega)).trans (hp x n hx)⟩

end leanSphincs.Evm.Geas.Ladder
