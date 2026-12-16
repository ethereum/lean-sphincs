module

public import Proof.Geas.LadderChain
import Proof.Evm.LinkRun

@[expose] public section
namespace leanSphincs.Evm.Geas
open Spec

namespace Ladder

private def leaf (H : Hashes Id) (sig : Bytes) (p a d : Wd) (off i : ℕ) :=
  high (links H ((header p a).take 37 ++ [UInt8.ofNat i,0,0,0])
    (load sig (off+4+20*i)) (nibble d i))

/-- A store at the end of the accumulated public key contributes only its
high 20 bytes to the enlarged prefix. The low 12 bytes can be overwritten. -/
private theorem extend (m : Mem) (i : ℕ) (w : Wd) :
    store m (138+20*i) w 96 (42+20*(i+1)) = m 96 (42+20*i) ++ high w := by
  unfold store write
  rw [show (decide (96+(42+20*(i+1)) ≤ 138+20*i) || decide (138+20*i+32 ≤ 96)) = false by
    simp; omega]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.max_eq_right (show 96 ≤ 138+20*i by omega),
    Nat.min_eq_left (show 96+(42+20*(i+1)) ≤ 138+20*i+32 by omega),
    show 96 < 138+20*i by omega, Nat.sub_self, List.drop_zero, lt_self_iff_false,
    List.append_nil, show 138+20*i-96 = 42+20*i by omega,
    show 96+(42+20*(i+1))-(138+20*i) = 20 by omega]
  rfl

private structure Inv (H : Hashes Id) (sig : Bytes) (p a d : Wd) (off i : ℕ) (m : Mem) : Prop where
  seed : Seed m p
  left : m 0 37 = (header p a).take 37
  right : m 38 3 = [0,0,0]
  init : i = 0 → m 0 41 = (header p a).take 37 ++ [0,0,0,0]
  buf : ∀ k : ℕ, k < 40 → high (word (m (960+20*k) 32)) = high (load sig (off+4+20*k))
  output : m 96 (42+20*i) = header p (a ||| (1 <<< 96)) ++
    (List.range i).flatMap (leaf H sig p a d off)

private theorem advance {H : Hashes Id} {sig : Bytes} {p a d : Wd} {off i : ℕ} {m u : Mem} {w : Wd}
    (inv : Inv H sig p a d off i m) (hi : i < 40) (keep : Keeps m u)
    (hw : high w = leaf H sig p a d off i) :
    Inv H sig p a d off (i+1) (store u (138+20*i) w) := by
  have frame (x n : ℕ) (h : x+n ≤ 37 ∨ (38 ≤ x ∧ x+n ≤ 41) ∨
      x = 96 ∧ n ≤ 42 ∨ 960 ≤ x) : store u (138+20*i) w x n = m x n := by
    unfold store
    rw [write_off _ _ _ _ _ _ (by omega), keep _ _ (by omega)]
  refine ⟨⟨(frame 0 10 (by decide)).trans inv.seed.1,
    (frame 96 10 (by decide)).trans inv.seed.2⟩, (frame 0 37 (by decide)).trans inv.left,
    (frame 38 3 (by decide)).trans inv.right, (by omega), ?_, ?_⟩
  · intro k hk
    rw [frame _ _ (by omega), inv.buf k hk]
  · rw [extend, keep _ _ (by omega), inv.output, hw, List.range_succ, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

private def count (d : Wd) (i : ℕ) :=
  ((linkChain (nibble d i)).filter fun op => op.tag == 32).length

private theorem count_digit (d : Wd) (i : ℕ) : count d i = 15 - nibble d i :=
  (show ∀ j : Fin 16, ((linkChain j.val).filter fun op => op.tag == 32).length = 15-j.val
    by decide +kernel) ⟨_,nibble_lt d i⟩

/-- Each chain costs at most 63 per executed hash plus 50 for dispatch and
storage, except that chain 0 omits the 9-gas chain-index update. -/
private theorem run (H : Hashes Id) (c : Input) (sig : Bytes) (p a d : Wd) (off : ℕ)
    (m : Mem) (inv : Inv H sig p a d off 0 m) (xs : List Wd) (room : xs.length ≤ 10)
    (n : ℕ) (hn : n ≤ 40) :
    ∃ u : Mem, Steps H c (start 0) (hot d ++ xs) m (start n) (hot d ++ xs) u
      (50*n-9 + 63*((List.range n).map (count d)).sum) ∧ Inv H sig p a d off n u := by
  induction n with
  | zero => exact ⟨m,.refl,inv⟩
  | succ i ih =>
    obtain ⟨v,hv,iv⟩ := ih (by omega)
    obtain ⟨u,w,h,hw,keep⟩ := Ladder.chain H c p a d xs room i hn v _
      iv.left iv.right iv.init (iv.buf i hn)
    refine ⟨_, (hv.trans h).more ?_, advance iv hn keep hw⟩
    rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, count_digit, charge]
    split <;> omega

end Ladder

/-- The copied buffer and address observations from `wots_start` suffice:
no calldata is accessed during the inline ladders. -/
theorem ladder_run (H : Hashes Id) (c : Input) (sig : Bytes) (p a d : Wd) (off : ℕ)
    (hit : packed d = 375) (m : Mem) (seed : Seed m p)
    (hdr : m 96 42 = header p (a ||| (1 <<< 96)))
    (ad : m 0 37 = (header p a).take 37 ∧ m 0 41 = (header p a).take 37 ++ [0,0,0,0] ∧
      m 38 3 = [0,0,0])
    (buf : ∀ i : ℕ, i < 40 → high (word (m (960+20*i) 32)) = high (load sig (off+4+20*i)))
    (xs : List Wd) (room : xs.length ≤ 10) :
    ∃ u : Mem, Steps H c 0x1fb8 (hot d ++ xs) m 0x3a8d (hot d ++ xs) u 16166 ∧
      Seed u p ∧ hash H (u 96 842) = chains H sig p a d off := by
  have inv : Ladder.Inv H sig p a d off 0 m :=
    ⟨seed,ad.1,ad.2.2,fun _ => ad.2.1,buf,by simpa using hdr⟩
  obtain ⟨u,h,iv⟩ := Ladder.run H c sig p a d off m inv xs room 40 (by decide)
  have total : ((List.range 40).map (Ladder.count d)).sum = 225 := chainHashes_eq d hit
  rw [total] at h
  exact ⟨u,h,iv.seed,congrArg (hash H) iv.output⟩

end leanSphincs.Evm.Geas
