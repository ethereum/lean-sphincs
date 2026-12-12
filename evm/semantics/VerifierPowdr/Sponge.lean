module

public import VerifierPowdr.Permute
public import Comparison.Hash

/-!
# Keccak-256: powdr's executable sponge and the local one

`sponge_eq` shows that `EvmSemantics.Crypto.Keccak.hash`, the executable Keccak-256 behind powdr's
`keccak256`, is the local `Evm.concrete.keccak256` on every input. The padded last block, the
absorbed whole blocks, the little-endian lane reads and the squeezed lanes agree; the permutations
agree by `Comparison.Pw.permute_eq`.
-/

@[expose] public section
namespace Comparison.Pw.Sponge
open leanSphincs leanSphincs.Keccak Model
open EvmSemantics.Crypto.Keccak (permute readLE64 writeLE64)

theorem fold_set {α : Type} [Inhabited α] {N : ℕ} (a : Vector α N) (g : ℕ → α → α) :
    ∀ n ≤ N, (List.range' 0 n).foldl (fun (b : Array α) i => b.set! i (g i b[i]!)) a.toArray =
      (Vector.ofFn fun i : Fin N => if i.val < n then g i a[i] else a[i]).toArray
  | 0, _ => by simp
  | n + 1, hn => by
    rw [List.range'_concat, List.foldl_append, fold_set a g n (by omega), Nat.zero_add,
      Nat.one_mul, List.foldl_cons, List.foldl_nil, Array.set!_eq_setIfInBounds,
      ← Vector.toArray_setIfInBounds]
    congr 1
    ext i hi
    have e : (Vector.ofFn fun i : Fin N => if i.val < n then g i a[i] else a[i]).toArray[n]! =
        a[n] := by
      rw [getElem!_pos _ n (by simp; omega)]
      simp
    rw [Vector.getElem_setIfInBounds hi, Vector.getElem_ofFn, Vector.getElem_ofFn, e]
    by_cases h : n = i
    · subst h; simp
    · by_cases h' : i < n
      · simp [h, h', show i < n + 1 by omega]
      · simp [h, h', show ¬ i < n + 1 by omega]

theorem byte_getD (bs : ByteArray) (n : ℕ) :
    (if h : n < bs.size then bs[n].toUInt64 else 0) = (bs.data.toList.getD n 0).toUInt64 := by
  split
  · rename_i h
    simp [List.getD_eq_getElem?_getD, h]
    rfl
  · rename_i h
    simp only [List.getD_eq_getElem?_getD, Array.getElem?_toList]
    rw [Array.getElem?_eq_none (by simpa using h)]
    rfl

theorem range'8 : List.range' 0 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl

theorem readLE64_eq (bs : ByteArray) (off : ℕ) (blk : List UInt8) (i : ℕ)
    (h : ∀ k < 8, blk.getD (8 * i + k) 0 = bs.data.toList.getD (off + k) 0) :
    readLE64 bs off = littleEndianLane blk i := by
  simp only [readLE64, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    pure_bind, byte_getD]
  simp (disch := decide) only [littleEndianLane, Comparison.Hash.range8, List.foldl_cons, List.foldl_nil, h, Std.Legacy.Range.size]
  rfl
theorem bget (b : ByteArray) (i : ℕ) : b[i]! = b.data.toList.getD i 0 := by
  by_cases h : i < b.size
  · rw [getElem!_pos b i h]
    simp only [List.getD_eq_getElem?_getD, Array.getElem?_toList]
    rw [Array.getElem?_eq_getElem (show i < b.data.size from h)]
    rfl
  · rw [getElem!_neg b i h]
    simp only [List.getD_eq_getElem?_getD, Array.getElem?_toList]
    rw [Array.getElem?_eq_none (by simpa using h)]
    rfl
/-- The padded last block of `bs`, its remaining bytes starting at `remBase`, as `hash` builds it. -/
def padE (bs : ByteArray) (remBase : ℕ) : ByteArray :=
  let rem := bs.size - remBase
  let block : ByteArray := (List.range' 0 rem).foldl (fun b i => b.set! i bs[remBase + i]!)
    ⟨Array.replicate 136 0⟩
  let block := block.set! rem (block[rem]! ^^^ 1)
  block.set! 135 (block[135]! ^^^ 128)

theorem vget (v : Vector UInt8 136) (m : ℕ) (h : m < 136) : v.toArray.toList.getD m 0 = v[m] := by
  simp [List.getD_eq_getElem?_getD, h]

theorem block1_data (bs : ByteArray) (rb rem : ℕ) (h : rem ≤ 136) :
    ((List.range' 0 rem).foldl (fun b i => b.set! i bs[rb + i]!) (⟨Array.replicate 136 0⟩ : ByteArray)).data =
      (Vector.ofFn fun i : Fin 136 => if i.val < rem then bs[rb + i.val]! else 0).toArray := by
  have key := List.foldl_hom ByteArray.data (g₁ := fun (b : ByteArray) i => b.set! i bs[rb + i]!)
    (g₂ := fun (b : Array UInt8) i => b.set! i bs[rb + i]!) (l := List.range' 0 rem)
    (init := ⟨Array.replicate 136 0⟩) (fun _ _ => rfl)
  rw [← key]
  have := fold_set (Vector.replicate 136 (0 : UInt8)) (fun i _ => bs[rb + i]!) rem h
  exact this

theorem padE_getD (bs : ByteArray) (rb : ℕ) (h2 : bs.size - rb < 136) (m : ℕ)
    (hm : m < 136) :
    (padE bs rb).data.toList.getD m 0 = (padBlock padFirst (bs.data.toList.drop rb)).getD m 0 := by
  have hlen : (bs.data.toList.drop rb).length = bs.size - rb := by simp
  rw [Comparison.Hash.getD_padBlock _ _ _ (by omega) hm, hlen]
  simp only [padE]
  generalize hb : List.foldl _ _ _ = b1
  have hd := hb ▸ block1_data bs rb (bs.size - rb) (by omega)
  simp only [bget, ByteArray.set!, Array.set!_eq_setIfInBounds, hd, ← Vector.toArray_setIfInBounds,
    vget _ _ hm, vget _ _ (show 135 < 136 by decide), vget _ _ h2, Vector.getElem_setIfInBounds hm,
    Vector.getElem_setIfInBounds (show 135 < 136 by decide), Vector.getElem_ofFn]
  have hd2 : (List.drop rb bs.data.toList).getD m 0 = bs.data.toList.getD (rb + m) 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [hd2]
  generalize bs.size - rb = r at *
  by_cases e1 : m = 135
  · subst e1
    by_cases e2 : r = 135
    · subst e2; simp [padFirst, padLast]
    · simp [e2, Ne.symm e2, padLast, show ¬ 135 < r by omega]
  · by_cases e2 : r = m
    · subst e2; simp [e1, Ne.symm e1, padFirst]
    · simp [e1, Ne.symm e1, e2, Ne.symm e2]
theorem and255 (x : UInt64) : (x &&& 255).toUInt8 = x.toUInt8 := by
  apply UInt8.toNat_inj.mp
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_and]
  rw [show UInt64.toNat 255 = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  

theorem writeLE64_eq (out : ByteArray) (w : UInt64) :
    (writeLE64 out w).data.toList = out.data.toList ++ wordBytes w := by
  simp only [writeLE64, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    pure_bind, and255, Id.run_pure, Std.Legacy.Range.size, Nat.reduceSub, Nat.reduceAdd, Nat.reduceDiv, range'8,
    List.foldl_cons, List.foldl_nil, ByteArray.push, Array.toList_push, wordBytes, Comparison.Hash.range8,
    List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]


/-- XOR the lanes `L 0, …, L 16` into a state, as `hash` absorbs a block. -/
def absorbE (L : ℕ → UInt64) (st : Array UInt64) : Array UInt64 :=
  (List.range' 0 17).foldl (fun st j => st.set! j (st[j]! ^^^ L j)) st

/-- The first four lanes of a state as 32 little-endian bytes, as `hash` squeezes. -/
def squeezeE (st : Array UInt64) : ByteArray :=
  (List.range' 0 4).foldl (fun out j => writeLE64 out st[j]!) ByteArray.empty

theorem size_range (n : ℕ) : ([:n] : Std.Legacy.Range).size = n := by
  simp [Std.Legacy.Range.size]

theorem hash_unfold (bs : ByteArray) : EvmSemantics.Crypto.Keccak.hash bs = squeezeE (permute (absorbE
    (fun j => readLE64 (padE bs (bs.size / 136 * 136)) (j * 8))
    ((List.range' 0 (bs.size / 136)).foldl
      (fun st blk => permute (absorbE (fun j => readLE64 bs (blk * 136 + j * 8)) st))
      (Array.replicate 25 0)))) := by
  simp only [EvmSemantics.Crypto.Keccak.hash, Id.run, Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl, pure_bind, size_range, Nat.reduceDiv, Nat.reduceSub]
  rfl

theorem absorbE_eq (L : ℕ → UInt64) (v : KeccakState) :
    absorbE L v.toArray =
      (Vector.ofFn fun i : Fin 25 => if i.val < 17 then lane v i ^^^ L i else lane v i).toArray := by
  have := fold_set v (fun i x => x ^^^ L i) 17 (by decide)
  refine this.trans (congrArg Vector.toArray (Vector.ext fun i hi => ?_))
  simp only [Vector.getElem_ofFn, Comparison.Hash.lane_eq _ _ hi]
  rfl

/-- The permutation as the sponge applies it. -/
abbrev perm : KeccakState → Id KeccakState := fun s => pure (keccakF1600 s)

theorem block_eq (hP : ∀ a : KeccakState, permute a.toArray = (keccakF1600 a).toArray)
    (L : ℕ → UInt64) (blk : List UInt8) (v : KeccakState)
    (hL : ∀ i < 17, L i = littleEndianLane blk i) :
    permute (absorbE L v.toArray) = (Id.run (absorbBlockWith perm v blk)).toArray := by
  rw [absorbE_eq, hP]
  show _ = (keccakF1600 (Vector.ofFn fun i : Fin 25 =>
    if i.val < 17 then lane v i ^^^ littleEndianLane blk i else lane v i)).toArray
  refine congrArg (fun s => (keccakF1600 s).toArray) (Vector.ext fun i hi => ?_)
  simp only [Vector.getElem_ofFn]
  split
  · rename_i h; rw [hL i h]
  · rfl

theorem full_lane (bs : ByteArray) (s i : ℕ) (hi : i < 17) :
    readLE64 bs (s * 136 + i * 8) = littleEndianLane ((bs.data.toList.drop (s * 136)).take rate) i := by
  refine readLE64_eq _ _ _ _ fun k hk => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, rate,
    show 8 * i + k < 136 by omega, ↓reduceIte, show s * 136 + (8 * i + k) = s * 136 + i * 8 + k by omega]

theorem last_lane (bs : ByteArray) (rb i : ℕ) (h : bs.size - rb < 136) (hi : i < 17) :
    readLE64 (padE bs rb) (i * 8) = littleEndianLane (padBlock padFirst (bs.data.toList.drop rb)) i := by
  refine readLE64_eq _ _ _ _ fun k hk => ?_
  rw [padE_getD bs rb h _ (by omega), show 8 * i + k = i * 8 + k by omega]

theorem absorb_loop (hP : ∀ a : KeccakState, permute a.toArray = (keccakF1600 a).toArray)
    (bs : ByteArray) : ∀ n s (v : KeccakState), bs.size / 136 = s + n →
    permute (absorbE (fun j => readLE64 (padE bs (bs.size / 136 * 136)) (j * 8))
      ((List.range' s n).foldl
        (fun st blk => permute (absorbE (fun j => readLE64 bs (blk * 136 + j * 8)) st)) v.toArray)) =
      (Id.run (absorbWith perm padFirst n v (bs.data.toList.drop (s * 136)))).toArray
  | 0, s, v, hs => by
    rw [List.range'_zero, List.foldl_nil, Nat.add_zero] at *
    rw [hs]
    exact block_eq hP _ _ v fun i hi => last_lane bs _ i (by omega) hi
  | n + 1, s, v, hs => by
    rw [List.range'_succ, List.foldl_cons, block_eq hP _ _ v fun i hi => full_lane bs s i hi,
      absorb_loop hP bs n (s + 1) _ (by omega)]
    simp only [absorbWith, List.drop_drop, rate, Nat.succ_mul]
    rfl

theorem squeezeE_eq (v : KeccakState) :
    (squeezeE v.toArray).data.toList = digestBytes #v[lane v 0, lane v 1, lane v 2, lane v 3] := by
  simp only [squeezeE, show List.range' 0 4 = [0, 1, 2, 3] from rfl, List.foldl_cons, List.foldl_nil,
    writeLE64_eq, digestBytes, Array.getElem!_eq_getD]
  rfl

theorem sponge_eq_of (hP : ∀ a : KeccakState, permute a.toArray = (keccakF1600 a).toArray)
    (b : ByteArray) :
    (EvmSemantics.Crypto.Keccak.hash b).data.toList = leanSphincs.Evm.concrete.keccak256 b.data.toList := by
  have h := absorb_loop hP b (b.size / 136) 0 (Vector.replicate 25 0) (by omega)
  rw [Nat.zero_mul, List.drop_zero] at h
  rw [hash_unfold, show (Array.replicate 25 0 : Array UInt64) = (Vector.replicate 25 0).toArray from rfl, h,
    squeezeE_eq]
  simp only [leanSphincs.Evm.concrete, keccak256, keccak256With, rate, Array.length_toList]
  rfl

end Comparison.Pw.Sponge

namespace Comparison.Pw
open leanSphincs leanSphincs.Keccak Model

/-- powdr's executable Keccak-256 of a byte string is the local Keccak-256 of its bytes. -/
theorem sponge_eq (b : ByteArray) :
    (EvmSemantics.Crypto.Keccak.hash b).data.toList = leanSphincs.Evm.concrete.keccak256 b.data.toList :=
  Sponge.sponge_eq_of permute_eq b

end Comparison.Pw

/-- info: 'Comparison.Pw.sponge_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Comparison.Pw.sponge_eq
