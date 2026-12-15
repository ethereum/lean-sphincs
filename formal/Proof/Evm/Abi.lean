module

public import Proof.Evm.Reject
public import Proof.Evm.Bytes

@[expose] public section
namespace leanSphincs.Evm
open Spec

/-! The dispatcher, blocks `0x0` through `0x9d` with its reverts at `0xd`, `0x20` and `0xa5`:
the selector, value and ABI checks of `verify(bytes32,bytes32,bytes32,bytes32,bytes)` on
arbitrary calldata, and the layout of the accepted `bytes`. -/

/-- The calldata the dispatcher accepts, and the `bytes` argument it passes on. The guards are
the deployed ones, in order: at least four bytes, the selector, zero value, a signed check that
the five head words fit, a uint64 offset (any, not only the canonical `160`), a signed check that
the length word starts inside the calldata, a uint64 length, and an unsigned check that the
`bytes` end inside the calldata. Sizes are taken modulo `2^256` as `CALLDATASIZE` pushes them. -/
def decode (c : Input) : Option Bytes :=
  let size : Wd := BitVec.ofNat 256 c.data.length
  let off := load c.data 132
  let len := load c.data (off.toNat + 4)
  if size > 3 ∧ load c.data 0 >>> 224 = 0xf2fd7e98 ∧ c.value = 0 ∧
      (160 : Int) ≤ (size - 4).toInt ∧ off ≤ 0xffffffffffffffff ∧
      (off + 35).toInt < size.toInt ∧ len ≤ 0xffffffffffffffff ∧ off + len + 36 ≤ size then
    some ((c.data.drop (off.toNat + 36)).take len.toNat)
  else none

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

private theorem decode_some {c : Input} {sig : Bytes} (ok : decode c = some sig) :
    BitVec.ofNat 256 c.data.length > 3 ∧ load c.data 0 >>> 224 = 0xf2fd7e98 ∧ c.value = 0 ∧
      (160 : Int) ≤ (BitVec.ofNat 256 c.data.length - 4).toInt ∧
      load c.data 132 ≤ 0xffffffffffffffff ∧
      (load c.data 132 + 35).toInt < (BitVec.ofNat 256 c.data.length).toInt ∧
      load c.data ((load c.data 132).toNat + 4) ≤ 0xffffffffffffffff ∧
      load c.data 132 + load c.data ((load c.data 132).toNat + 4) + 36 ≤
        BitVec.ofNat 256 c.data.length ∧
      (c.data.drop ((load c.data 132).toNat + 36)).take
        (load c.data ((load c.data 132).toNat + 4)).toNat = sig := by
  simp only [decode] at ok
  split at ok
  · next h => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2, Option.some.inj ok⟩
  · cases ok

private theorem lt64 {x : Wd} (h : x ≤ 0xffffffffffffffff) : x.toNat < 2^64 := by
  rw [BitVec.le_def] at h
  simp only [BitVec.reduceToNat] at h
  omega

/-- The unsigned end check, in naturals: the `bytes` lie inside the calldata. -/
private theorem inside {o l : Wd} {S : ℕ} (ho : o ≤ 0xffffffffffffffff)
    (hl : l ≤ 0xffffffffffffffff) (h : o + l + 36 ≤ BitVec.ofNat 256 S) :
    o.toNat + 36 + l.toNat ≤ S := by
  have := lt64 ho
  have := lt64 hl
  rw [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat] at h
  simp only [BitVec.reduceToNat] at h
  rw [Nat.mod_eq_of_lt (show o.toNat + l.toNat < 2^256 by omega),
    Nat.mod_eq_of_lt (show o.toNat + l.toNat + 36 < 2^256 by omega)] at h
  have := Nat.mod_le S (2^256)
  omega

/-- The five-word head check of block `0x29`, which adds `-4` as a constant. -/
private theorem head_fits {S : Wd} (h : (160 : Int) ≤ (S - 4).toInt) :
    ¬ (S + 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc).toInt <
      (160 : Wd).toInt := by
  rw [show (0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc : Wd) = -4 by decide,
    ← BitVec.sub_eq_add_neg, show (160 : Wd).toInt = 160 by decide]
  omega

private theorem load_window (l : Bytes) (B L i : ℕ) (hi : i + 32 ≤ L) (hl : B + L ≤ l.length) :
    load l (B + i) = load ((l.drop B).take L) i := by
  unfold load
  rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
  simp only [List.length_take, List.length_drop]
  rw [Nat.sub_eq_zero_of_le (by omega), Nat.sub_eq_zero_of_le (by omega)]

private theorem slice_window (l : Bytes) (B L i n : ℕ) (hi : i + n ≤ L) (hl : B + L ≤ l.length) :
    slice l (B + i) n = (((l.drop B).take L).drop i).take n := by
  unfold slice
  rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega),
    Nat.sub_eq_zero_of_le (by omega)]
  simp

/-- What an accepted call passes on: a uint64-length signature at `sigBase`. -/
theorem decoded (c : Input) (sig : Bytes) (ok : decode c = some sig) :
    sig.length < 2^64 ∧ (sig.length = 6732 → Calldata c sig) := by
  obtain ⟨-, -, -, -, g4, -, g6, g7, hs⟩ := decode_some ok
  have hin := inside g4 g6 g7
  have ho := lt64 g4
  have hl := lt64 g6
  have hb : sigBase c = (load c.data 132).toNat + 36 := by rw [sigBase, Nat.mod_eq_of_lt ho]
  have len : sig.length = (load c.data ((load c.data 132).toNat + 4)).toNat := by
    rw [← hs, List.length_take, List.length_drop]
    omega
  refine ⟨len ▸ hl, fun h6 => ⟨h6, fun i hi => ?_, fun i n hi => ?_⟩⟩
  · rw [hb, ← hs, load_window _ _ (load c.data ((load c.data 132).toNat + 4)).toNat i
      (by omega) (by omega)]
  · rw [hb, ← hs, slice_window _ _ (load c.data ((load c.data 132).toNat + 4)).toNat i n
      (by omega) (by omega)]

theorem sigBase_abi (sig : Bytes) (p r m n : Wd) : sigBase (abi sig p r m n) = 196 := by
  rw [sigBase, (load_word sig p r m n).2.2.2.2.1]
  rfl

/-- Calldata size minus four, as block `0x29` computes it (manual: `omega` on the sum modulo `2^256` is too slow for the kernel). -/
private theorem toNat_sub4 (S : ℕ) (h4 : 4 ≤ S) (hS : S < 2^255) :
    (BitVec.ofNat 256 S - 4).toNat = S - 4 := by
  rw [BitVec.sub_eq_add_neg,
    show (-4 : Wd) = 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc by decide,
    BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show S < 2^256 by omega)]
  simp only [BitVec.reduceToNat]
  rw [show S + 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc =
      (S - 4) + 2^256 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Canonical ABI calldata decodes to its signature. -/
theorem decode_abi (sig : Bytes) (p r m n : Wd) (h : sig.length < 2^64) :
    decode (abi sig p r m n) = some sig := by
  have w := load_word sig p r m n
  have hS := length_data sig p r m n
  have hpad : (32-sig.length%32)%32 < 32 := Nat.mod_lt _ (by omega)
  have hL : (BitVec.ofNat 256 sig.length).toNat = sig.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e164 : (160 : Wd).toNat + 4 = 164 := rfl
  have e196 : (160 : Wd).toNat + 36 = 196 := rfl
  simp only [decode]
  rw [w.2.2.2.2.1, e164, w.2.2.2.2.2, e196, hL, ite_eq_left]
  · have pre : (abi sig p r m n).data = ([0xf2,0xfd,0x7e,0x98] ++ bytes p ++ bytes r ++ bytes m ++
        bytes n ++ be 32 160 ++ be 32 sig.length) ++
          (sig ++ List.replicate ((32-sig.length%32)%32) 0) := by
      simp only [abi, List.append_assoc]
    rw [pre, List.drop_left' (by simp [length_bytes, length_be]), List.take_left' rfl]
  refine ⟨?_, load_selector sig p r m n, rfl, ?_, by decide, ?_, ?_, ?_⟩
  · rw [hS, GT.gt, BitVec.lt_def]
    simp only [BitVec.toNat_ofNat, BitVec.reduceToNat, Nat.reducePow]
    omega
  · have e := toNat_sub4 (abi sig p r m n).data.length (by omega) (by omega)
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [e]; omega), e]
    omega
  · rw [hS, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat, Nat.reducePow]
    split_ifs <;> omega
  · rw [BitVec.le_def, hL]
    simp only [BitVec.reduceToNat]
    omega
  · rw [hS, BitVec.le_def]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat, Nat.reducePow]
    omega

theorem calldata (sig : Bytes) (p r m n : Wd) (hs : sig.length = 6732) :
    Calldata (abi sig p r m n) sig :=
  (decoded _ sig (decode_abi sig p r m n (by omega))).2 hs

/-! The blocks, generic in the calldata. -/



set_option maxRecDepth 4096

private theorem body0 (H : Hashes Id) (c : Input) :
    Body program H c 950 0 [] zero b0 [16, flag (BitVec.ofNat 256 c.data.length > 3)]
      (store zero 64 128) 20 96 :=
  ⟨fetch_0, by decide, by rfl, by decide⟩

private theorem bodyd (H : Hashes Id) (c : Input) (μ : Mem) :
    Body program H c 950 0xd [] μ bd [0, 0] μ 5 0 :=
  ⟨fetch_d, by decide, by rfl, by decide⟩

private theorem body10 (H : Hashes Id) (c : Input) (μ : Mem) :
    Body program H c 950 0x10 [] μ b10
      [35, flag ((0xf2fd7e98 : Wd) = load c.data 0 >>> 224)] μ 21 0 :=
  ⟨fetch_10, by decide, by rfl, by decide⟩

private theorem body20 (H : Hashes Id) (c : Input) (μ : Mem) :
    Body program H c 950 0x20 [] μ b20 [0, 0] μ 5 0 :=
  ⟨fetch_20, by decide, by rfl, by decide⟩

private theorem body23 (H : Hashes Id) (c : Input) (μ : Mem) :
    Body program H c 950 0x23 [] μ b23 [165, c.value] μ 6 0 :=
  ⟨fetch_23, by decide, by rfl, by decide⟩

private theorem body29 (H : Hashes Id) (c : Input) (μ : Mem) :
    Body program H c 950 0x29 [] μ b29
      [165, flag ((BitVec.ofNat 256 c.data.length +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc).toInt <
          (160 : Wd).toInt)] μ 17 0 :=
  ⟨fetch_29, by decide, by rfl, by decide⟩

private theorem body53 (H : Hashes Id) (c : Input) (μ : Mem) :
    Body program H c 950 0x53 [] μ b53
      [165, flag (load c.data 132 > 0xffffffffffffffff), load c.data 36, load c.data 68, load c.data 100,
        load c.data 4, load c.data 132] μ 42 0 :=
  ⟨fetch_53, by decide, by rfl, by decide⟩

private theorem body71 (H : Hashes Id) (c : Input) (μ : Mem) (p r m n o : Wd) :
    Body program H c 950 0x71 [r, m, n, p, o] μ b71
      [165, flag (flag ((o + 35).toInt < (BitVec.ofNat 256 c.data.length).toInt) = 0),
        r, m, n, p, o] μ 20 0 :=
  ⟨fetch_71, by simp only [List.length_cons, List.length_nil]; decide, by rfl, by decide⟩

private theorem body7c (H : Hashes Id) (c : Input) (μ : Mem) (p r m n o : Wd) :
    Body program H c 950 0x7c [r, m, n, p, o] μ b7c
      [165, flag (load c.data (4 + o).toNat > 0xffffffffffffffff), o, r, m, n, p, load c.data (4 + o).toNat]
      μ 27 0 :=
  ⟨fetch_7c, by simp only [List.length_cons, List.length_nil]; decide, by rfl, by decide⟩

private theorem body91 (H : Hashes Id) (c : Input) (μ : Mem) (p r m n o l : Wd) :
    Body program H c 950 0x91 [o, r, m, n, p, l] μ b91
      [165, flag ((o + l) + 36 > BitVec.ofNat 256 c.data.length), o, r, m, n, p, l] μ 23 0 :=
  ⟨fetch_91, by simp only [List.length_cons, List.length_nil]; decide, by rfl, by decide⟩

private theorem body9d (H : Hashes Id) (c : Input) (μ : Mem) (p r m n o l : Wd) :
    Body program H c 950 0x9d [o, r, m, n, p, l] μ b9d
      [0x29d9, p, r, m, n, 36 + o, l] μ 12 0 :=
  ⟨fetch_9d, by simp only [List.length_cons, List.length_nil]; decide, by rfl, by decide⟩

private theorem bodya5 (H : Hashes Id) (c : Input) (μ : Mem) (st : List Wd) (h : st.length ≤ 6) :
    Body program H c 950 0xa5 st μ ba5 (0 :: 0 :: st) μ 6 0 :=
  ⟨fetch_a5, by change st.length + 3 ≤ 1024; omega, by rfl, by decide⟩

private theorem offset4 {o : Wd} (h : o ≤ 0xffffffffffffffff) : (4 + o).toNat = o.toNat + 4 := by
  have := lt64 h
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by simp only [BitVec.reduceToNat]; omega)]
  simp only [BitVec.reduceToNat]
  omega

/-- The dispatcher accepts exactly what `decode` accepts, at the path's exact gas. -/
theorem dispatch_valid (H : Hashes Id) (c : Input) (sig : Bytes) (ok : decode c = some sig)
    (out : Bytes) (g : ℕ)
    (k : Run H c out 0x29d9 [load c.data 4, load c.data 36, load c.data 68, load c.data 100,
      base c, BitVec.ofNat 256 sig.length] (store zero 64 128) g) :
    Run H c out 0 [] zero (g+276) := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, hs⟩ := decode_some ok
  have hin := inside g4 g6 g7
  have ho := lt64 g4
  have hl := lt64 g6
  have b7c := body7c H c (store zero 64 128) (load c.data 4) (load c.data 36) (load c.data 68)
    (load c.data 100) (load c.data 132)
  rw [offset4 g4] at b7c
  have eb : base c = 36 + load c.data 132 := by
    apply BitVec.eq_of_toNat_eq
    rw [base_nat, sigBase, Nat.mod_eq_of_lt ho, BitVec.toNat_add,
      Nat.mod_eq_of_lt (by simp only [BitVec.reduceToNat]; omega)]
    simp only [BitVec.reduceToNat]
    omega
  have el : BitVec.ofNat 256 sig.length = load c.data ((load c.data 132).toNat + 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [← hs, List.length_take, List.length_drop, BitVec.toNat_ofNat]
    rw [Nat.min_eq_left (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [eb, el] at k
  refine .branch (body0 H c) rfl (fun _ => dest_10) (rest := g + 246) (by omega) ?_
  rw [ite_eq_right (flag_ne g0)]
  refine .branch (body10 H c _) rfl (fun _ => dest_23) (rest := g + 215) (by omega) ?_
  rw [ite_eq_right (flag_ne g1.symm)]
  refine .branch (body23 H c _) rfl (fun _ => dest_a5) (rest := g + 199) (by omega) ?_
  rw [ite_eq_left g2]
  refine .branch (body29 H c _) rfl (fun _ => dest_a5) (rest := g + 172) (by omega) ?_
  rw [ite_eq_left (flag_eq (head_fits g3))]
  refine .branch (body53 H c _) rfl (fun _ => dest_a5) (rest := g + 120) (by omega) ?_
  rw [ite_eq_left (flag_eq (BitVec.not_lt.mpr g4))]
  refine .branch (body71 H c _ _ _ _ _ _) rfl (fun _ => dest_a5) (rest := g + 90) (by omega) ?_
  rw [ite_eq_left (flag_eq (flag_ne g5))]
  refine .branch b7c rfl (fun _ => dest_a5) (rest := g + 53) (by omega) ?_
  rw [ite_eq_left (flag_eq (BitVec.not_lt.mpr g6))]
  refine .branch (body91 H c _ _ _ _ _ _ _) rfl (fun _ => dest_a5) (rest := g + 20) (by omega) ?_
  rw [ite_eq_left (flag_eq (BitVec.not_lt.mpr g7))]
  exact .jump (body9d H c _ _ _ _ _ _ _) rfl dest_29d9 (by omega) k

/-- Calldata that `decode` refuses reverts within the same gas. -/
theorem dispatch_invalid (H : Hashes Id) (c : Input) (bad : decode c = none) :
    Rejects H c 0 [] zero 276 := by
  have a5 := bodya5 H c (store zero 64 128)
  refine .branch (body0 H c) rfl (fun _ => dest_10) (rest := 246) (by omega) ?_
  by_cases g0 : BitVec.ofNat 256 c.data.length > 3
  swap
  · rw [ite_eq_left (flag_eq g0), show 0 + b0.encode.length = 0xd from rfl]
    exact .revert (bodyd H c _) rfl (by omega)
  rw [ite_eq_right (flag_ne g0)]
  refine .branch (body10 H c _) rfl (fun _ => dest_23) (rest := 215) (by omega) ?_
  by_cases g1 : load c.data 0 >>> 224 = 0xf2fd7e98
  swap
  · rw [ite_eq_left (flag_eq (Ne.symm g1)), show (16 : Wd).toNat + b10.encode.length = 0x20 from rfl]
    exact .revert (body20 H c _) rfl (by omega)
  rw [ite_eq_right (flag_ne g1.symm)]
  refine .branch (body23 H c _) rfl (fun _ => dest_a5) (rest := 199) (by omega) ?_
  by_cases g2 : c.value = 0
  swap
  · rw [ite_eq_right g2]
    exact .revert (a5 [] (by decide)) rfl (by omega)
  rw [ite_eq_left g2]
  refine .branch (body29 H c _) rfl (fun _ => dest_a5) (rest := 172) (by omega) ?_
  by_cases g3 : (160 : Int) ≤ (BitVec.ofNat 256 c.data.length - 4).toInt
  swap
  · rw [ite_eq_right (flag_ne (by
      rw [show (0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc : Wd) = -4 by
        decide, ← BitVec.sub_eq_add_neg, show (160 : Wd).toInt = 160 by decide]
      omega))]
    exact .revert (a5 [] (by decide)) rfl (by omega)
  rw [ite_eq_left (flag_eq (head_fits g3))]
  refine .branch (body53 H c _) rfl (fun _ => dest_a5) (rest := 120) (by omega) ?_
  by_cases g4 : load c.data 132 ≤ 0xffffffffffffffff
  swap
  · rw [ite_eq_right (flag_ne (BitVec.not_le.mp g4))]
    exact .revert (a5 _ (by simp)) rfl (by omega)
  rw [ite_eq_left (flag_eq (BitVec.not_lt.mpr g4))]
  refine .branch (body71 H c _ _ _ _ _ _) rfl (fun _ => dest_a5) (rest := 90) (by omega) ?_
  by_cases g5 : (load c.data 132 + 35).toInt < (BitVec.ofNat 256 c.data.length).toInt
  swap
  · rw [ite_eq_right (flag_ne (flag_eq g5))]
    exact .revert (a5 _ (by simp)) rfl (by omega)
  rw [ite_eq_left (flag_eq (flag_ne g5))]
  have b7c := body7c H c (store zero 64 128) (load c.data 4) (load c.data 36) (load c.data 68)
    (load c.data 100) (load c.data 132)
  rw [offset4 g4] at b7c
  refine .branch b7c rfl (fun _ => dest_a5) (rest := 53) (by omega) ?_
  by_cases g6 : load c.data ((load c.data 132).toNat + 4) ≤ 0xffffffffffffffff
  swap
  · rw [ite_eq_right (flag_ne (BitVec.not_le.mp g6))]
    exact .revert (a5 _ (by simp)) rfl (by omega)
  rw [ite_eq_left (flag_eq (BitVec.not_lt.mpr g6))]
  refine .branch (body91 H c _ _ _ _ _ _ _) rfl (fun _ => dest_a5) (rest := 20) (by omega) ?_
  by_cases g7 : load c.data 132 + load c.data ((load c.data 132).toNat + 4) + 36 ≤
      BitVec.ofNat 256 c.data.length
  swap
  · rw [ite_eq_right (flag_ne (BitVec.not_le.mp g7))]
    exact .revert (a5 _ (by simp)) rfl (by omega)
  simp only [decode] at bad
  rw [ite_eq_left ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩] at bad
  cases bad

/-- Canonical calldata, as `decode_abi` decodes it. -/
theorem entry (H : Hashes Id) (sig : Bytes) (p r m n : Wd) (h : sig.length < 2^64) (out : Bytes)
    (g : ℕ) (k : Run H (abi sig p r m n) out 0x29d9
      [p,r,m,n,base (abi sig p r m n),BitVec.ofNat 256 sig.length] (store zero 64 128) g) :
    Run H (abi sig p r m n) out 0 [] zero (g+276) := by
  have w := load_word sig p r m n
  have v := dispatch_valid H _ sig (decode_abi sig p r m n h) out g
  rw [w.1, w.2.1, w.2.2.1, w.2.2.2.1] at v
  exact v k

end leanSphincs.Evm
