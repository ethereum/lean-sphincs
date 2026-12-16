module

public import Proof.Geas.Hot
import Proof.Geas.False
import Proof.Evm.Reduction

@[expose] public section
namespace leanSphincs.Evm.Geas
open Spec

/- The first piece stores the encoding input, hashes it, then installs the two
addresses and tests the digit sum. Keep the opcode operand order here. -/
private def encMem (m : Mem) (a v counter : Wd) : Mem :=
  store (store (store m 10 ((7 <<< 96) ||| a)) 42 v) 62 counter

private def addrMem (m : Mem) (a : Wd) : Mem :=
  store (store m 106 ((1 <<< 96) ||| a)) 10 a

private def loDigits (d : Wd) := (d >>> 96) &&& 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
private def hiDigits (d : Wd) := (d >>> 100) &&& 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f

private def rawHi (d : Wd) := 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f &&& ((d >>> 96) >>> 4)
private def rawLo (d : Wd) := 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f &&& (d >>> 96)

private def rawSum (d : Wd) : Wd :=
  let a := rawHi d + rawLo d
  let b := (0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff &&& (a >>> 8)) +
    (0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff &&& a)
  65535 &&& ((0x1000100010001000100010001000100010001 * b) >>> 144)

private theorem checkBody (H : Hashes Id) (c : Input) (a v ptr : Wd) (m : Mem)
    (xs : List Wd) (room : xs.length ≤ 10) :
    let w := encMem m a v (load c.data ptr.toNat)
    let d := hash H (w 0 66)
    Body H c 0x1ec2 (ptr :: a :: v :: xs) m 0x1f85 87
      (0x3b0a :: (375 ^^^ rawSum d) :: rawHi d :: rawLo d :: ptr :: xs) (addrMem w a) 209 := by
  exact body (ops := Listing.b1ec2.ops) (top := 138) rfl
    (by change xs.length + 3 + 55 ≤ 1024; omega) (by block_rfl) (by decide)

private theorem rawHi_eq (d : Wd) : rawHi d = hiDigits d := by
  have sh : (d >>> 96) >>> 4 = d >>> 100 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_ushiftRight, ← Nat.add_assoc]
  rw [rawHi, sh, BitVec.and_comm]; rfl

private theorem rawLo_eq (d : Wd) : rawLo d = loDigits d := BitVec.and_comm _ _

private theorem rawSum_eq (d : Wd) : rawSum d = packed d := by
  simp only [rawSum, rawHi_eq, rawLo_eq, hiDigits, loDigits, packed,
    BitVec.and_comm, BitVec.add_comm, BitVec.mul_comm]
  rfl

private theorem copyBody (H : Hashes Id) (c : Input) (d ptr : Wd) (m : Mem)
    (xs : List Wd) (room : xs.length ≤ 10) :
    Body H c 0x1f85 (hiDigits d :: loDigits d :: ptr :: xs) m 0x1fb8 0 (hot d ++ xs)
      (write m 960 800 (slice c.data (4 + ptr).toNat 800)) 108 := by
  exact body (ops := Listing.b1f85.ops) (top := 1760) rfl
    (by change xs.length + 3 + 11 ≤ 1024; omega) (by block_rfl) (by decide)

theorem wots_end (H : Hashes Id) (c : Input) (d ret : Wd) (m : Mem) (xs : List Wd)
    (room : xs.length ≤ 9) (dst : target ret.toNat = true) :
    Steps H c 0x3a8d (hot d ++ ret :: xs) m ret.toNat (hash H (m 96 842) :: xs) m 221 := by
  have b : Body H c 0x3a8d (hot d ++ ret :: xs) m 0x3a9b 86
      (ret :: hash H (m 96 842) :: xs) m 213 :=
    body (ops := Listing.b3a8d.ops) (top := 938) rfl
      (by change xs.length + 7 + 10 ≤ 1024; omega) (by block_rfl) (by decide)
  exact Steps.jump b dst

private theorem encMem_hash (H : Hashes Id) (c : Input) (sig : Bytes) (hc : Data c sig)
    (p a v : Wd) (off : ℕ) (fit : off + 804 ≤ 6772) (m : Mem) (seed : Seed m p) :
    hash H (encMem m a v (load c.data (324 + off)) 0 66) = encoding H sig p a v off := by
  have ctr := congrArg (List.take 4) (hc.highAt off (by omega))
  simp only [high, List.take_take] at ctr
  change (bytes (load c.data (324 + off))).take 4 = (sig.drop off).take 4 at ctr
  unfold encoding
  apply congrArg (hash H)
  change (((m 0 10 ++ (bytes ((7 <<< 96) ||| a)).take 32 ++ []) ++ (bytes v).take 20 ++ []) ++
    (bytes (load c.data (324 + off))).take 4 ++ []) = _
  simp only [List.append_nil, ctr, BitVec.or_comm (7 <<< 96), seed.1,
    List.take_of_length_le (length_bytes _).le, header, high]

/- The chain index and step fields are zero when the base address is installed. -/
private theorem addrZeros (a : Wd) (ha : a <<< 192 = 0) :
    ((bytes a).drop 27).take 4 = [0,0,0,0] ∧ ((bytes a).drop 28).take 3 = [0,0,0] := by
  have shift := congrArg BitVec.toNat ha
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at shift
  change a.toNat * 2^192 % 2^256 = 0 at shift
  have low : a.toNat % 256^8 = 0 := by omega
  have z : ((bytes a).drop 24).take 8 = [0,0,0,0,0,0,0,0] := by
    rw [bytes_slice a 24 8 (by decide), show 32 - 24 - 8 = 0 by decide, pow_zero,
      Nat.div_one, ← be_mod, low]
    rfl
  have h₁ := congrArg (fun bs => (bs.drop 3).take 4) z
  have h₂ := congrArg (fun bs => (bs.drop 4).take 3) z
  simp only [List.drop_take, List.drop_drop, List.take_take] at h₁ h₂
  exact ⟨h₁, h₂⟩

private theorem headers (m : Mem) (p a : Wd) (seed : Seed m p) (ha : a <<< 192 = 0) :
    let u := addrMem m a
    u 96 42 = header p (a ||| (1 <<< 96)) ∧
    (u 0 37 = (header p a).take 37 ∧ u 0 41 = (header p a).take 37 ++ [0,0,0,0] ∧
      u 38 3 = [0,0,0]) := by
  have h : (header p a).take 37 = (bytes p).take 10 ++ (bytes a).take 27 := by
    rw [header, List.take_append, List.take_take, List.length_take, length_bytes]; rfl
  obtain ⟨z₁, z₂⟩ := addrZeros a ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · change m 96 10 ++ (bytes ((1 <<< 96) ||| a)).take 32 ++ [] = _
    rw [List.append_nil, List.take_of_length_le (length_bytes _).le, seed.2, BitVec.or_comm]; rfl
  · change m 0 10 ++ (bytes a).take 27 ++ [] = _
    rw [List.append_nil, seed.1, h]
  · change m 0 10 ++ (bytes a).take (27+4) ++ [] = _
    rw [List.append_nil, seed.1, h, List.take_add, z₁, List.append_assoc]
  · change [] ++ ((bytes a).drop 28).take 3 ++ [] = _
    rw [List.nil_append, List.append_nil, z₂]

/- The last MLOAD straddles the copied range, so only its low twelve bytes
come from the old memory. Their length matters for big-endian decoding. -/
private theorem starts (sig : Bytes) (len : sig.length = 6772) (off : ℕ)
    (fit : off + 804 ≤ 6772) (m : Mem) (pad : (m 1760 12).length = 12)
    (i : ℕ) (hi : i < 40) :
    high (word (write m 960 800 ((sig.drop (off+4)).take 800) (960+20*i) 32)) =
      high (load sig (off+4+20*i)) := by
  rw [high_load sig _ (by omega)]
  have overlap : (decide (960+20*i+32 ≤ 960) || decide (960+800 ≤ 960+20*i)) = false := by
    simp; omega
  simp only [write, overlap, Bool.false_eq_true, ↓reduceIte,
    Nat.max_eq_left (show 960 ≤ 960+20*i by omega), lt_self_iff_false, List.nil_append,
    Nat.add_sub_cancel_left, List.drop_take, List.drop_drop]
  by_cases inside : i < 39
  · rw [Nat.min_eq_left (show 960+20*i+32 ≤ 960+800 by omega), Nat.add_sub_cancel_left,
      ite_eq_right (by omega), List.append_nil, List.take_take,
      Nat.min_eq_left (show 32 ≤ 800-20*i by omega), high,
      bytes_word _ (by simp only [List.length_take, List.length_drop]; omega), List.take_take]
    rfl
  · have last : i = 39 := by omega
    subst i
    change high (word (((sig.drop (off+4+20*39)).take 20).take 20 ++ m 1760 12)) = _
    rw [List.take_take, Nat.min_self, high,
      bytes_word _ (by simp only [List.length_append, List.length_take, List.length_drop, pad]; omega),
      List.take_append_of_le_length (by simp only [List.length_take, List.length_drop]; omega),
      List.take_take, Nat.min_self]

theorem wots_start (H : Hashes Id) (c : Input) (sig : Bytes) (hc : Data c sig)
    (p a v : Wd) (off : ℕ) (fit : off + 804 ≤ 6772) (ha : a <<< 192 = 0) (m : Mem)
    (seed : Seed m p) (pad : (m 1760 12).length = 12) (xs : List Wd) (room : xs.length ≤ 10) :
    let d := encoding H sig p a v off
    let st := BitVec.ofNat 256 (324+off) :: a :: v :: xs
    (packed d ≠ 375 → Done H c 0x1ec2 st m (.ret (answer false)) 232) ∧
    (packed d = 375 → ∃ u : Mem, Steps H c 0x1ec2 st m 0x1fb8 (hot d ++ xs) u 327 ∧
      Seed u p ∧ u 96 42 = header p (a ||| (1 <<< 96)) ∧
      (u 0 37 = (header p a).take 37 ∧ u 0 41 = (header p a).take 37 ++ [0,0,0,0] ∧
        u 38 3 = [0,0,0]) ∧
      (∀ i : ℕ, i < 40 → high (word (u (960+20*i) 32)) = high (load sig (off+4+20*i)))) := by
  intro d st
  let ptr := BitVec.ofNat 256 (324+off)
  have hp : ptr.toNat = 324 + off := by
    unfold ptr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let w := encMem m a v (load c.data (324 + off))
  have b := checkBody H c a v ptr m xs room
  dsimp only at b
  rw [hp, encMem_hash H c sig hc p a v off fit m seed, rawSum_eq, rawHi_eq, rawLo_eq] at b
  have jump := Steps.branch b (fun _ => by rfl)
  have test : (375 ^^^ packed d) = 0 ↔ packed d = 375 := by
    change (375 ^^^ packed d) = 0#256 ↔ _
    rw [BitVec.xor_eq_zero_iff, eq_comm]
  change Steps H c 0x1ec2 st m (if (375 ^^^ packed d) = 0 then 0x1f85 else 0x3b0a)
    (hiDigits d :: loDigits d :: ptr :: xs) (addrMem w a) 219 at jump
  constructor
  · intro miss
    rw [ite_eq_right (mt test.mp miss)] at jump
    exact Done.pre jump (return_false H c _ _ (by simp only [List.length_cons]; omega))
  · intro hit
    rw [ite_eq_left (test.mpr hit)] at jump
    have src : (4 + ptr).toNat = 324 + (off + 4) := by
      rw [BitVec.toNat_add, hp, show (4 : Wd).toNat = 4 by rfl, Nat.mod_eq_of_lt (by omega)]
      omega
    have copy := copyBody H c d ptr (addrMem w a) xs room
    rw [src, hc.copyAt (off+4) 800 (by omega)] at copy
    have hdr := headers w p a seed ha
    exact ⟨_, Steps.trans jump (Steps.line copy), seed, hdr.1, hdr.2,
      starts sig hc.len off fit (addrMem w a) pad⟩

end leanSphincs.Evm.Geas
