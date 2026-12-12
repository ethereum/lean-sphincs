module

public import Proof.Evm.Frame
public import Proof.Evm.Bytes

@[expose] public section
namespace leanSphincs.Evm
open Spec

/-! The dispatcher, blocks `0x0` through `0x9d`: the selector, value and ABI checks of
`verify(bytes32,bytes32,bytes32,bytes32,bytes)` on `abi sig p r m n`, and the calldata layout. -/

private theorem flag_ne {q : Prop} [Decidable q] (h : q) : flag q ≠ 0 := by
  simp [flag, h]

private theorem flag_eq {q : Prop} [Decidable q] (h : ¬q) : flag q = 0 := by
  simp [flag, h]

private theorem foldl_toNat (n : ℕ) (b : Bytes) :
    b.foldl (fun n byte ↦ 256 * n + byte.toNat) n = n * 256 ^ b.length + toNat b := by
  induction b generalizing n with
  | nil => simp [toNat]
  | cons x b ih =>
    simp only [List.foldl_cons, toNat, List.length_cons] at ih ⊢
    rw [ih, ih (256 * 0 + x.toNat), pow_succ]
    ring

private theorem toNat_append (a b : Bytes) : toNat (a ++ b) = toNat a * 256 ^ b.length + toNat b := by
  rw [toNat, List.foldl_append]
  exact foldl_toNat _ _

private theorem load_append (l rest : Bytes) (i : ℕ) (h : i + 32 ≤ l.length) :
    load (l ++ rest) i = load l i := by
  rw [load, load, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]
  simp only [List.length_append, List.length_drop]
  congr 3
  omega

private theorem load_at (pre w : Bytes) (i : ℕ) (hi : pre.length = i) (hw : w.length = 32) :
    load (pre ++ w) i = word w := by
  subst hi
  rw [load, List.drop_left, List.take_of_length_le (by omega)]
  simp [hw]

private theorem word_be (x : ℕ) : word (be 32 x) = BitVec.ofNat 256 x := by
  apply BitVec.eq_of_toNat_eq
  rw [word, BitVec.toNat_ofNat, BitVec.toNat_ofNat, toNat_be, show 256 ^ 32 = 2 ^ 256 by norm_num,
    Nat.mod_mod]

private theorem data_eq (sig : Bytes) (p r m n : Wd) :
    (abi sig p r m n).data = [0xf2,0xfd,0x7e,0x98] ++ (bytes p ++ (bytes r ++ (bytes m ++
      (bytes n ++ (be 32 160 ++ (be 32 sig.length ++
        (sig ++ List.replicate ((32-sig.length%32)%32) 0))))))) := by
  simp only [abi, List.append_assoc]

private theorem length_data (sig : Bytes) (p r m n : Wd) :
    (abi sig p r m n).data.length = 196 + sig.length + (32-sig.length%32)%32 := by
  simp only [data_eq, List.length_append, length_bytes, length_be, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

private theorem load_selector (sig : Bytes) (p r m n : Wd) :
    load (abi sig p r m n).data 0 >>> 224 = 0xf2fd7e98 := by
  have e : load (abi sig p r m n).data 0 =
      word ([0xf2,0xfd,0x7e,0x98] ++ be 28 (p.toNat / 256 ^ 4)) := by
    have hl : 32 ≤ (abi sig p r m n).data.length := by rw [length_data]; omega
    rw [load, List.drop_zero, (List.replicate_eq_nil_iff _).mpr (by omega), List.append_nil, data_eq,
      List.take_append, List.take_of_length_le (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub]
    rw [List.take_append_of_le_length (by rw [length_bytes]; omega)]
    have := bytes_slice p 0 28 (by omega)
    rw [List.drop_zero] at this
    rw [this]
  rw [e, word, toNat_append, toNat_be, length_be, show toNat [0xf2,0xfd,0x7e,0x98] = 0xf2fd7e98 by rfl]
  apply BitVec.eq_of_toNat_eq
  have h := Nat.mod_lt (p.toNat / 256 ^ 4) (show 0 < 256 ^ 28 by positivity)
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  norm_num at h ⊢
  omega

private theorem load_word (sig : Bytes) (p r m n : Wd) :
    load (abi sig p r m n).data 4 = p ∧ load (abi sig p r m n).data 36 = r ∧
      load (abi sig p r m n).data 68 = m ∧ load (abi sig p r m n).data 100 = n ∧
      load (abi sig p r m n).data 132 = 160 ∧
      load (abi sig p r m n).data 164 = BitVec.ofNat 256 sig.length := by
  simp only [abi]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    repeat rw [load_append _ _ _ (by simp only [List.length_append, length_bytes, length_be,
      List.length_cons, List.length_nil]; omega)]
  · rw [load_at _ _ 4 rfl (length_bytes p), word_bytes]
  · rw [load_at _ _ 36 (by simp [length_bytes]) (length_bytes r), word_bytes]
  · rw [load_at _ _ 68 (by simp [length_bytes]) (length_bytes m), word_bytes]
  · rw [load_at _ _ 100 (by simp [length_bytes]) (length_bytes n), word_bytes]
  · rw [load_at _ _ 132 (by simp [length_bytes]) (length_be _ _), word_be]; rfl
  · rw [load_at _ _ 164 (by simp [length_bytes, length_be]) (length_be _ _), word_be]

theorem calldata (sig : Bytes) (p r m n : Wd) (hs : sig.length = 6732) :
    Calldata (abi sig p r m n) sig := by
  have pre : (abi sig p r m n).data = ([0xf2,0xfd,0x7e,0x98] ++ bytes p ++ bytes r ++ bytes m ++
      bytes n ++ be 32 160 ++ be 32 sig.length) ++ (sig ++ List.replicate 20 0) := by
    simp only [abi, List.append_assoc, hs]
  have hpre : ([0xf2,0xfd,0x7e,0x98] ++ bytes p ++ bytes r ++ bytes m ++
      bytes n ++ be 32 160 ++ be 32 sig.length : Bytes).length = 196 := by
    simp [length_bytes, length_be]
  have drop : ∀ i, ((abi sig p r m n).data.drop (196+i)) = (sig ++ List.replicate 20 0).drop i := by
    intro i
    rw [pre, ← hpre, List.drop_append]
    simp
  refine ⟨hs, fun i hi => ?_, fun i k hi => ?_⟩
  · rw [load, load, drop, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp; omega)]
    simp only [List.length_append, List.length_drop, List.length_replicate, hs]
    rw [Nat.sub_eq_zero_of_le (by omega), Nat.sub_eq_zero_of_le (by omega)]
  · rw [slice, drop, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp; omega), length_data]
    simp [hs]
    omega

/-! The blocks, generic in the calldata. -/

private def FF : Wd := 0xffffffffffffffff

set_option maxRecDepth 4096

private theorem body0 (H : Hashes Id) (c : Input) :
    Body program H c 1024 0 [] zero b0 [16, flag (BitVec.ofNat 256 c.data.length > 3)]
      (store zero 64 128) 20 96 :=
  ⟨fetch_0, by decide, by rfl, by decide⟩

private theorem body10 (H : Hashes Id) (c : Input) (μ : Mem) :
    Body program H c 1024 0x10 [] μ b10
      [35, flag ((0xf2fd7e98 : Wd) = load c.data 0 >>> 224)] μ 21 0 :=
  ⟨fetch_10, by decide, by rfl, by decide⟩

private theorem body23 (H : Hashes Id) (c : Input) (μ : Mem) :
    Body program H c 1024 0x23 [] μ b23 [165, c.value] μ 6 0 :=
  ⟨fetch_23, by decide, by rfl, by decide⟩

private theorem body29 (H : Hashes Id) (c : Input) (μ : Mem) :
    Body program H c 1024 0x29 [] μ b29
      [165, flag ((BitVec.ofNat 256 c.data.length +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc).toInt <
          (160 : Wd).toInt)] μ 17 0 :=
  ⟨fetch_29, by decide, by rfl, by decide⟩

private theorem body53 (H : Hashes Id) (c : Input) (μ : Mem) :
    Body program H c 1024 0x53 [] μ b53
      [165, flag (load c.data 132 > FF), load c.data 36, load c.data 68, load c.data 100,
        load c.data 4, load c.data 132] μ 42 0 :=
  ⟨fetch_53, by decide, by rfl, by decide⟩

private theorem body71 (H : Hashes Id) (c : Input) (μ : Mem) (p r m n : Wd) :
    Body program H c 1024 0x71 [r, m, n, p, 160] μ b71
      [165, flag (flag (((160 : Wd) + 35).toInt < (BitVec.ofNat 256 c.data.length).toInt) = 0),
        r, m, n, p, 160] μ 20 0 :=
  ⟨fetch_71, by simp only [List.length_cons, List.length_nil]; decide, by rfl, by decide⟩

private theorem body7c (H : Hashes Id) (c : Input) (μ : Mem) (p r m n : Wd) :
    Body program H c 1024 0x7c [r, m, n, p, 160] μ b7c
      [165, flag (load c.data 164 > FF), 160, r, m, n, p, load c.data 164] μ 27 0 :=
  ⟨fetch_7c, by simp only [List.length_cons, List.length_nil]; decide, by rfl, by decide⟩

private theorem body91 (H : Hashes Id) (c : Input) (μ : Mem) (p r m n l : Wd) :
    Body program H c 1024 0x91 [160, r, m, n, p, l] μ b91
      [165, flag ((160 + l) + 36 > BitVec.ofNat 256 c.data.length), 160, r, m, n, p, l] μ 23 0 :=
  ⟨fetch_91, by simp only [List.length_cons, List.length_nil]; decide, by rfl, by decide⟩

private theorem body9d (H : Hashes Id) (c : Input) (μ : Mem) (p r m n l : Wd) :
    Body program H c 1024 0x9d [160, r, m, n, p, l] μ b9d
      [0x29d9, p, r, m, n, 196, l] μ 12 0 :=
  ⟨fetch_9d, by simp only [List.length_cons, List.length_nil]; decide, by rfl, by decide⟩

/-- Calldata size minus four, as block `0x29` computes it (manual: `omega` on the sum modulo `2^256` is too slow for the kernel). -/
private theorem toNat_sub4 (S : ℕ) (h4 : 4 ≤ S) (hS : S < 2^255) :
    (BitVec.ofNat 256 S +
      0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc).toNat = S - 4 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show S < 2^256 by omega)]
  simp only [BitVec.reduceToNat]
  rw [show S + 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc =
      (S - 4) + 2^256 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- The dispatcher on any calldata with the layout of `abi`: `L` is the length of the `bytes`. -/
private theorem dispatch (H : Hashes Id) (c : Input) (L : ℕ) (p r m n : Wd) (out : Bytes) (g : ℕ)
    (h : L < 2^64) (hS : c.data.length = 196 + L + (32-L%32)%32)
    (hsel : load c.data 0 >>> 224 = 0xf2fd7e98) (hv : c.value = 0)
    (hp : load c.data 4 = p) (hr : load c.data 36 = r) (hm : load c.data 68 = m)
    (hn : load c.data 100 = n) (ho : load c.data 132 = 160)
    (hl : load c.data 164 = BitVec.ofNat 256 L)
    (k : Run H c out 0x29d9 [p,r,m,n,196,BitVec.ofNat 256 L] (store zero 64 128) g) :
    Run H c out 0 [] zero (g+1000) := by
  have hpad : (32-L%32)%32 < 32 := Nat.mod_lt _ (by omega)
  have h0 : flag (BitVec.ofNat 256 c.data.length > 3) ≠ 0 :=
    flag_ne (by
      rw [hS, GT.gt, BitVec.lt_def]
      simp only [BitVec.toNat_ofNat, BitVec.reduceToNat, Nat.reducePow]
      omega)
  have h10 : flag ((0xf2fd7e98 : Wd) = load c.data 0 >>> 224) ≠ 0 := flag_ne hsel.symm
  have h29 : flag ((BitVec.ofNat 256 c.data.length +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc).toInt <
          (160 : Wd).toInt) = 0 := flag_eq (by
    have e := toNat_sub4 c.data.length (by omega) (by omega)
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [e]; omega), e,
      show (160 : Wd).toInt = 160 by decide]
    omega)
  have h53 : flag ((160 : Wd) > FF) = 0 := flag_eq (by decide)
  have h71 : flag (flag (((160 : Wd) + 35).toInt <
      (BitVec.ofNat 256 c.data.length).toInt) = 0) = 0 := flag_eq (flag_ne (by
    rw [hS, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat, Nat.reducePow]
    split_ifs <;> omega))
  have h7c : flag (BitVec.ofNat 256 L > FF) = 0 :=
    flag_eq (by
      simp only [FF, GT.gt, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.reduceToNat, Nat.reducePow]
      omega)
  have h91 : flag ((160 + BitVec.ofNat 256 L) + 36 > BitVec.ofNat 256 c.data.length) = 0 :=
    flag_eq (by
      rw [hS, GT.gt, BitVec.lt_def]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat, Nat.reducePow]
      omega)
  have b53 := body53 H c (store zero 64 128)
  rw [hp, hr, hm, hn, ho] at b53
  have b7c := body7c H c (store zero 64 128) p r m n
  rw [hl] at b7c
  refine .branch (body0 H c) rfl (fun _ => dest_10) (rest := g + 960) (by omega) ?_
  rw [ite_eq_right h0]
  refine .branch (body10 H c _) rfl (fun _ => dest_23) (rest := g + 920) (by omega) ?_
  rw [ite_eq_right h10]
  refine .branch (body23 H c _) rfl (fun _ => dest_a5) (rest := g + 900) (by omega) ?_
  rw [ite_eq_left hv]
  refine .branch (body29 H c _) rfl (fun _ => dest_a5) (rest := g + 870) (by omega) ?_
  rw [ite_eq_left h29]
  refine .branch b53 rfl (fun _ => dest_a5) (rest := g + 810) (by omega) ?_
  rw [ite_eq_left h53]
  refine .branch (body71 H c _ p r m n) rfl (fun _ => dest_a5) (rest := g + 780) (by omega) ?_
  rw [ite_eq_left h71]
  refine .branch b7c rfl (fun _ => dest_a5) (rest := g + 740) (by omega) ?_
  rw [ite_eq_left h7c]
  refine .branch (body91 H c _ p r m n _) rfl (fun _ => dest_a5) (rest := g + 700) (by omega) ?_
  rw [ite_eq_left h91]
  exact .jump (body9d H c _ p r m n _) rfl dest_29d9 (by omega) k

theorem entry (H : Hashes Id) (sig : Bytes) (p r m n : Wd) (h : sig.length < 2^64) (out : Bytes)
    (g : ℕ) (k : Run H (abi sig p r m n) out 0x29d9 [p,r,m,n,196,BitVec.ofNat 256 sig.length]
      (store zero 64 128) g) :
    Run H (abi sig p r m n) out 0 [] zero (g+1000) :=
  have w := load_word sig p r m n
  dispatch H _ sig.length p r m n out g h (length_data sig p r m n) (load_selector sig p r m n) rfl
    w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 k

end leanSphincs.Evm
